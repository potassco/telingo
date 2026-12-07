"""
Transformation of temporal programs into incremental programs.
"""

from functools import singledispatchmethod
from typing import Any, TypeAlias

from clingo.ast.aggregates import SetAggregateElement
from clingo.ast.body import BodyAggregate, BodyConditionalLiteral, BodySetAggregate, BodySimpleLiteral, BodyTheoryAtom
from clingo.ast.head import HeadAggregateElement, HeadConditionalLiteral, HeadSimpleLiteral, HeadTheoryAtom
from clingo.ast.literals import LiteralBoolean, LiteralComparison, LiteralSymbolic, Sign
from clingo.ast.statements import (
    OptimizeElement,
    Statement,
    StatementDefined,
    StatementEdge,
    StatementExternal,
    StatementHeuristic,
    StatementOptimize,
    StatementProgram,
    StatementProject,
    StatementProjectSignature,
    StatementRule,
    StatementShow,
    StatementShowSignature,
    StatementWeakConstraint,
)
from clingo.ast.terms import ArgumentTuple, Term, TermFunction, TermSymbolic
from clingo.core import Library, Location
from clingo.symbol import SymbolType

from .head import HeadTransformer
from .term import FuturePredicate, TermTransformer
from .transformer import (
    Transformer,
    g_time_parameter_name,
    g_time_parameter_name_alt,
    is_constraint,
    is_normal,
    str_location,
    time_term,
)

__all__ = ["ConstraintParts", "ProgramTransformer"]

ConstraintParts: TypeAlias = dict[tuple[str, int], list[tuple[Statement, Statement]]]
"""
Maps program parts and the number of steps their constraints look into the
future to pairs of the transformed and the original constraint.
"""

_BODY_STATEMENTS = (
    StatementRule,
    StatementWeakConstraint,
    StatementShow,
    StatementProject,
    StatementExternal,
    StatementEdge,
    StatementHeuristic,
)


def _theory_name(term: Term) -> str | None:
    """
    Return the name of a theory atom if it has no arguments.
    """
    match term:
        case TermFunction(name=name, pool=[]) | TermFunction(name=name, pool=[ArgumentTuple(arguments=[])]):
            return name
        case TermSymbolic(symbol=sym) if sym.type == SymbolType.Function and not sym.arguments:
            return sym.name
    return None


class ProgramTransformer(Transformer):
    """
    Rewrites all temporal operators in a logic program.

    Statements should be passed one after the other to `transform`.
    """

    def __init__(
        self,
        lib: Library,
        future_predicates: set[FuturePredicate],
        constraint_parts: ConstraintParts,
        aux_rules: list[Statement],
    ) -> None:
        """
        Create a program transformer.

        Args:
            lib: The library to store AST nodes in.
            future_predicates: Set to record predicates referring to the future.
            constraint_parts: Mapping to record constraints referring to the
                future, which have to be regrounded.
            aux_rules: List to record auxiliary rules that have to be added to
                the always program part.
        """
        super().__init__(lib)
        # rules in the final part are put into the always part with the
        # __final atom in their body; this flag indicates that the atom has to
        # be appended
        self._final = False
        # whether the head of a rule is being visited
        self._head = False
        # whether the current statement is a constraint
        self._constraint = False
        # whether the child nodes are in the scope of a negation
        self._negation = False
        # whether the current statement is a normal rule
        self._normal = False
        # the maximum number of steps a rule looks into the future (stored in
        # a list to pass it by reference)
        self._max_shift = [0]
        # the name of the current program part
        self._part = "initial"
        self._term_transformer = TermTransformer(lib, future_predicates)
        self._head_transformer = HeadTransformer(lib)
        self._constraint_parts = constraint_parts
        self._aux_rules = aux_rules

    @property
    def aux_signatures(self) -> set[tuple[str, int]]:
        """
        Signatures of auxiliary predicates introduced when translating heads.
        """
        return self._head_transformer.signatures

    # {{{1 helpers

    def _final_literal(self, loc: Location, param: Term | None = None) -> LiteralSymbolic:
        """
        Create the literal `__final` or `__final(param)`.
        """
        lib = self.lib
        pool = [ArgumentTuple(lib, [param])] if param is not None else []
        return LiteralSymbolic(lib, loc, Sign.NoSign, TermFunction(lib, loc, "__final", pool))

    def _append_final(self, stm: Statement, param: Term | None = None) -> Statement:
        """
        Append the `__final` atom to the body of the given statement.
        """
        lib = self.lib
        lit = self._final_literal(stm.location, param)
        if isinstance(stm, _BODY_STATEMENTS):
            return stm.update(lib, body=[*stm.body, BodySimpleLiteral(lib, lit)])
        if isinstance(stm, StatementOptimize):
            elements = [elem.update(lib, condition=[*elem.condition, lit]) for elem in stm.elements]
            return stm.update(lib, elements=elements)
        return stm

    def _atom(self, atom: Term) -> Term:
        """
        Add a time parameter to an atom outside of a rule head or body.
        """
        return self._term_transformer(atom, False, True, False, self._max_shift)

    # {{{1 entry point

    def transform(self, stm: Statement) -> Statement | None:
        """
        Transform the given statement.

        Returns None if the statement is to be removed.
        """
        if self._final:
            stm = self._append_final(stm)
        ret = self.visit(stm)
        if ret is False:
            return None
        return stm if ret is None else ret

    # {{{1 visitor

    @singledispatchmethod
    def visit(self, node: Any) -> Any:
        """
        Rewrite temporal operators in the given node.
        """
        return self.fallback(node)

    @visit.register
    def _(self, rule: StatementRule) -> StatementRule | bool:
        """
        Set the state flags when visiting a rule.

        After that the head and body of the rule are visited in the right
        context. Returns False if the rule has been moved into a separate
        program part.
        """
        lib = self.lib
        try:
            self._head = True
            self._max_shift = [0]
            self._constraint = is_constraint(rule)
            self._normal = is_normal(rule)
            head = self(rule.head)
            self._head = False
            body = [self(lit) for lit in rule.body]
            rule = rule.update(lib, head=head, body=body)
            if self._max_shift[0] > 0 and not self._final:
                final = self._append_final(rule, time_term(lib, rule.location, g_time_parameter_name_alt))
                self._constraint_parts.setdefault((self._part, self._max_shift[0]), []).append((final, rule))
                return False
        finally:
            self._head = False
            self._max_shift = [0]
            self._constraint = False
            self._normal = False
        return rule

    def _visit_literal(self, literal: Any) -> Any:
        """
        Remove the head flag for negative head literals and track negation.
        """
        head, negation = self._head, self._negation
        try:
            self._negation = literal.sign != Sign.NoSign
            self._head = self._head and literal.sign == Sign.NoSign
            return self.fallback(literal)
        finally:
            self._negation = negation
            self._head = head

    visit.register(LiteralBoolean, _visit_literal)
    visit.register(LiteralComparison, _visit_literal)
    visit.register(BodyAggregate, _visit_literal)
    visit.register(BodySetAggregate, _visit_literal)

    @visit.register
    def _(self, literal: LiteralSymbolic) -> LiteralSymbolic:
        """
        Rewrites the atom of the given literal appending a time parameter.

        If this atom appears in a head then it is also replaced by a
        corresponding future atom defined later.
        """
        head = self._head and literal.sign == Sign.NoSign
        replace_future = head
        fail_future = not self._constraint and (not head or not self._normal)
        fail_past = head
        atom = self._term_transformer(literal.atom, replace_future, fail_future, fail_past, self._max_shift)
        return literal.update(self.lib, atom=atom)

    def _visit_conditional(self, node: Any) -> Any:
        """
        Make sure that conditions are traversed as non-head literals.
        """
        literal = self(node.literal)
        head = self._head
        try:
            self._head = False
            condition = [self(lit) for lit in node.condition]
        finally:
            self._head = head
        return node.update(self.lib, literal=literal, condition=condition)

    visit.register(HeadConditionalLiteral, _visit_conditional)
    visit.register(BodyConditionalLiteral, _visit_conditional)
    visit.register(SetAggregateElement, _visit_conditional)
    visit.register(HeadAggregateElement, _visit_conditional)

    @visit.register
    def _(self, elem: OptimizeElement) -> OptimizeElement | None:
        head = self._head
        try:
            self._head = False
            return self.fallback(elem)
        finally:
            self._head = head

    def _replace_theory_atom(
        self, atom: BodyTheoryAtom | HeadTheoryAtom, sign: Sign, name: str
    ) -> HeadSimpleLiteral | BodySimpleLiteral:
        """
        Replace the theory atoms `&initial`, `&final`, `&true`, and `&false`.

        They are replaced by corresponding literals.
        """
        lib, loc = self.lib, atom.location
        if self._head:
            sign = Sign.Double
        if name in ("initial", "final"):
            term = TermFunction(lib, loc, f"__{name}", [ArgumentTuple(lib, [time_term(lib, loc)])])
            literal = LiteralSymbolic(lib, loc, sign, term)
        else:
            literal = LiteralBoolean(lib, loc, sign, name == "true")
        return HeadSimpleLiteral(lib, literal) if self._head else BodySimpleLiteral(lib, literal)

    def _visit_theory_atom(self, atom: BodyTheoryAtom | HeadTheoryAtom, negation: bool) -> Any:
        """
        Rewrites theory atoms related to temporal formulas.

        An atom of form `&tel {...}` is rewritten to `&tel(k) {...}`, atoms of
        form `&initial` and `&final` are rewritten to `__initial` and
        `__final`, and atoms of form `&true` and `&false` are rewritten to
        `#true` and `#false`.
        """
        lib = self.lib
        name = _theory_name(atom.name)
        if name is None:
            return None
        sign = getattr(atom, "sign", Sign.NoSign)
        if name == "del":
            if not negation and not self._constraint:
                raise RuntimeError(f"dynamic formulas not supported in this context: {str_location(atom.location)}")
            loc = atom.name.location
            return atom.update(lib, name=TermFunction(lib, loc, "del", [ArgumentTuple(lib, [time_term(lib, loc)])]))
        if name == "tel":
            if isinstance(atom, HeadTheoryAtom):
                literal, rules = self._head_transformer.transform(atom)
                self._aux_rules.extend(rules)
                return HeadSimpleLiteral(lib, literal)
            if not negation and not self._constraint:
                raise RuntimeError(f"temporal formulas not supported in this context: {str_location(atom.location)}")
            elements = []
            for element in atom.elements:
                if len(element.tuple) != 1:
                    raise RuntimeError(f"invalid temporal formula: {str_location(atom.location)}")
                elements.append(element.update(lib, condition=[self(lit) for lit in element.condition]))
            term = self._term_transformer(atom.name, False, True, True, self._max_shift)
            return atom.update(lib, name=term, elements=elements)
        if name in ("initial", "final", "true", "false"):
            return self._replace_theory_atom(atom, sign, name)
        return None

    @visit.register
    def _(self, atom: BodyTheoryAtom) -> Any:
        negation = self._negation
        try:
            self._negation = atom.sign != Sign.NoSign
            return self._visit_theory_atom(atom, self._negation)
        finally:
            self._negation = negation

    @visit.register
    def _(self, atom: HeadTheoryAtom) -> Any:
        return self._visit_theory_atom(atom, self._negation)

    @visit.register
    def _(self, prg: StatementProgram) -> StatementProgram:
        """
        Add the time parameters to the given program directive.

        Furthermore, the final program part is turned into an always program
        part and the base part into an initial part.
        """
        name = prg.name
        self._final = name == "final"
        if name == "final":
            name = "always"
        elif name == "base":
            name = "initial"
        self._part = name
        arguments = [*prg.arguments, g_time_parameter_name, g_time_parameter_name_alt]
        return prg.update(self.lib, name=name, arguments=arguments)

    def _visit_signature(self, sig: Any) -> Any:
        """
        Adjust the arity of signatures.

        For example `#show p/2` becomes `#show p/3` because all occurrences of
        atoms over `p` are extended with a time parameter.
        """
        return sig.update(self.lib, arity=sig.arity + 1)

    visit.register(StatementShowSignature, _visit_signature)
    visit.register(StatementProjectSignature, _visit_signature)
    visit.register(StatementDefined, _visit_signature)

    def _visit_atom_statement(self, stm: Any) -> Any:
        """
        Add time parameters to atoms in external, projection, and heuristic directives.
        """
        return stm.update(self.lib, atom=self._atom(stm.atom), body=[self(lit) for lit in stm.body])

    visit.register(StatementExternal, _visit_atom_statement)
    visit.register(StatementProject, _visit_atom_statement)
    visit.register(StatementHeuristic, _visit_atom_statement)
