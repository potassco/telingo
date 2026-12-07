"""
Translation of (ground) theory atoms in rule heads into rules.
"""

import itertools
from collections.abc import Sequence
from dataclasses import dataclass
from functools import reduce
from typing import Final, TypeAlias, cast

from clingo.base import TheoryAtom, TheoryTerm, TheoryTermType
from clingo.core import Library
from clingo.symbol import Function, Number, Symbol

from . import body as bd
from .formula import (
    AddFormula,
    Context,
    Formula,
    create_shift,
    create_symbol,
    g_arithmetic_operators,
    g_binary_operators,
    g_tel_operators,
    g_unary_operators,
)

__all__ = [
    "HeadFormula",
    "HeadNode",
    "TelAtom",
    "TelClause",
    "TelConstant",
    "TelNegation",
    "TelNext",
    "TelShift",
    "TelUntil",
    "create_formula",
    "translate_formula",
]

# {{{1 head formulas


class _Node:
    """
    Base class of head formulas providing their string representation.
    """

    def __str__(self) -> str:
        """
        Return the string representation of the formula.
        """
        return formula_to_str(cast("HeadNode", self))

    @property
    def _rep(self) -> str:
        """
        The unique representation of the formula.
        """
        return str(self)


@dataclass(frozen=True, eq=False)
class TelAtom(_Node):
    """
    An atom with its classical sign.
    """

    positive: bool
    name: str
    arguments: Sequence[Symbol]


@dataclass(frozen=True, eq=False)
class TelNext(_Node):
    """
    A formula referring to a next state.
    """

    lhs: int
    rhs: "HeadNode"
    weak: bool


@dataclass(frozen=True, eq=False)
class TelUntil(_Node):
    """
    An until or release formula.

    If the left-hand side is missing, the formula is an eventually or always
    formula.
    """

    lhs: "HeadNode | None"
    rhs: "HeadNode"
    until: bool


@dataclass(frozen=True, eq=False)
class TelClause(_Node):
    """
    A conjunction or disjunction of formulas.
    """

    elements: Sequence["HeadNode"]
    conjunctive: bool


@dataclass(frozen=True, eq=False)
class TelNegation(_Node):
    """
    A (default) negated formula.
    """

    rhs: "HeadNode"


@dataclass(frozen=True, eq=False)
class TelConstant(_Node):
    """
    A Boolean constant.
    """

    value: bool


@dataclass(frozen=True, eq=False)
class TelShift(_Node):
    """
    A double negated formula shifted by the given number of steps.
    """

    lhs: int
    rhs: "HeadNode"


HeadNode: TypeAlias = TelAtom | TelNext | TelUntil | TelClause | TelNegation | TelConstant | TelShift
"""A formula in a rule head."""


def formula_to_str(x: HeadNode) -> str:
    """
    Convert the given head formula into a string.
    """
    match x:
        case TelAtom(positive, name, arguments):
            args = f"({','.join(map(str, arguments))})" if arguments else ""
            return f"{'' if positive else '-'}{name}{args}"
        case TelNext(lhs, rhs, weak):
            return f"({lhs}{'>:' if weak else '>'}{rhs})"
        case TelUntil(lhs, rhs, until):
            return f"({'' if lhs is None else lhs}{'>?' if until else '>*'}{rhs})"
        case TelClause([element], _):
            return str(element)
        case TelClause(elements, conjunctive):
            return f"({('&' if conjunctive else '|').join(map(str, elements))})"
        case TelNegation(rhs):
            return f"(~{rhs})"
        case TelConstant(value):
            return "&true" if value else "&false"
        case TelShift(lhs, rhs):
            if lhs < 0:
                return f"(~(~({-lhs}<{rhs})))"
            if lhs > 0:
                return f"(~(~({lhs}>{rhs})))"
            return f"(~(~{rhs}))"


# {{{1 theory terms to head formulas

_operators: Final = g_binary_operators | g_unary_operators | g_tel_operators | g_arithmetic_operators


def create_atom(lib: Library, rep: TheoryTerm, add_formula: AddFormula, positive: bool) -> HeadNode:
    """
    Convert the given theory term into an atom with the given sign.

    Raises:
        RuntimeError: If the theory term does not represent an atom.
    """
    if rep.type == TheoryTermType.Symbol:
        return add_formula(TelAtom(positive, rep.name, []))
    if rep.type == TheoryTermType.Function:
        if rep.name == "-" and len(rep.arguments) == 1:
            return create_atom(lib, rep.arguments[0], add_formula, not positive)
        if rep.name not in _operators:
            return add_formula(TelAtom(positive, rep.name, [create_symbol(lib, arg) for arg in rep.arguments]))
    raise RuntimeError(f"invalid atom: {rep}")


def _create_temporal(lib: Library, rep: TheoryTerm, add_formula: AddFormula) -> HeadNode:
    """
    Convert a theory term whose name is a temporal operator into a formula.
    """
    args = rep.arguments
    if rep.name in ("<", "<:", "<;", "<:;", "<*", "<?", "<<"):
        raise RuntimeError(f"invalid temporal formula: {rep}")
    rhs = create_formula(lib, args[-1], add_formula)
    if rep.name in (">", ">:"):
        n = 1 if len(args) == 1 else create_shift(args[0])
        return rhs if n == 0 else add_formula(TelNext(n, rhs, rep.name == ">:"))
    lhs = None if len(args) == 1 else create_formula(lib, args[0], add_formula)
    match rep.name:
        case ";>" | ";>:":
            assert lhs is not None
            return add_formula(TelClause([lhs, TelNext(1, rhs, rep.name == ";>:")], True))
        case ">*" | ">?":
            return add_formula(TelUntil(lhs, rhs, rep.name == ">?"))
    assert rep.name == ">>"
    final = add_formula(TelAtom(True, "__final", []))
    rhs = add_formula(TelClause([add_formula(TelNegation(final)), rhs], False))
    return add_formula(TelUntil(None, rhs, False))


def create_formula(lib: Library, rep: TheoryTerm, add_formula: AddFormula) -> HeadNode:
    """
    Convert the given theory term into a head formula.

    Raises:
        RuntimeError: If the theory term does not represent a head formula.
    """
    if rep.type == TheoryTermType.Symbol:
        return create_atom(lib, rep, add_formula, True)
    if rep.type != TheoryTermType.Function:
        raise RuntimeError(f"invalid temporal formula: {rep}")
    args = rep.arguments
    if rep.name in g_binary_operators and len(args) == 2:
        if rep.name not in ("|", "&"):
            raise RuntimeError(f"invalid temporal formula: {rep}")
        lhs = create_formula(lib, args[0], add_formula)
        rhs = create_formula(lib, args[1], add_formula)
        return add_formula(TelClause([lhs, rhs], rep.name == "&"))
    if rep.name in g_unary_operators and len(args) == 1:
        return add_formula(TelNegation(create_formula(lib, args[0], add_formula)))
    if rep.name in g_tel_operators:
        return _create_temporal(lib, rep, add_formula)
    if rep.name == "&":
        arg = args[0]
        if arg.type != TheoryTermType.Symbol:
            raise RuntimeError(f"invalid temporal formula: {rep}")
        if arg.name in ("initial", "final"):
            return add_formula(TelNegation(TelNegation(TelAtom(True, f"__{arg.name}", []))))
        if arg.name in ("true", "false"):
            return add_formula(TelConstant(arg.name == "true"))
        raise RuntimeError(f"unknown identifier: {rep}")
    return create_atom(lib, rep, add_formula, True)


# {{{1 translation of head formulas

ShiftedNode: TypeAlias = TelAtom | TelShift | TelClause
"""A formula where everything not referring to the current step is shifted."""


def shift_formula(x: HeadNode, shift: int) -> ShiftedNode:
    """
    Shift the given formula by the given number of steps.

    Subformulas not referring to the current step are double negated, which
    allows for moving them into rule bodies.
    """
    match x:
        case TelAtom():
            return x if shift == 0 else TelShift(-shift, x)
        case TelNext(lhs, rhs, weak):
            if lhs <= shift:
                return shift_formula(rhs, shift - lhs)
            return TelShift(0, TelNext(lhs - shift, rhs, weak))
        case TelUntil(lhs, rhs, until):
            inner: HeadNode = TelNext(1, x, not until)
            if lhs is not None:
                inner = TelClause([lhs, inner], until)
            return shift_formula(TelClause([rhs, inner], not until), shift)
        case TelClause(elements, conjunctive):
            return TelClause([shift_formula(element, shift) for element in elements], conjunctive)
        case TelNegation() | TelConstant():
            return TelShift(-shift, x)
        case TelShift():
            return x


def unfold_formula(x: ShiftedNode) -> list[list[TelAtom | TelShift]]:
    """
    Unfold the given shifted formula into a conjunction of clauses.
    """
    match x:
        case TelAtom() | TelShift():
            return [[x]]
        case TelClause(elements, conjunctive):
            parts = [unfold_formula(cast(ShiftedNode, element)) for element in elements]
            if conjunctive:
                return [clause for part in parts for clause in part]
            return [list(itertools.chain.from_iterable(clauses)) for clauses in itertools.product(*parts)]


def head_formula_to_body_formula(x: HeadNode, add_formula: AddFormula) -> bd.BodyFormula:
    """
    Convert the given head formula into a body formula.
    """
    match x:
        case TelAtom(positive, name, arguments):
            return add_formula(bd.Atom(name, arguments, positive))
        case TelNext(lhs, rhs, weak):
            return add_formula(bd.Next(head_formula_to_body_formula(rhs, add_formula), lhs, weak))
        case TelUntil(lhs, rhs, until):
            left = None if lhs is None else head_formula_to_body_formula(lhs, add_formula)
            right = head_formula_to_body_formula(rhs, add_formula)
            formula = add_formula(bd.TelFormulaN(">?" if until else ">*", left, right))
            formula.set_future(add_formula(bd.Next(formula, 1, not until)))
            return formula
        case TelClause(elements, conjunctive):
            op = "&" if conjunctive else "|"
            formulas = [head_formula_to_body_formula(element, add_formula) for element in elements]
            return reduce(lambda lhs, rhs: add_formula(bd.BooleanFormula(op, lhs, rhs)), formulas)
        case TelNegation(rhs):
            return add_formula(bd.Negation(head_formula_to_body_formula(rhs, add_formula)))
        case TelConstant(value):
            return add_formula(bd.BooleanConstant(value))
        case TelShift():
            raise TypeError("unexpected shifted formula")


def translate_clause(clause: Sequence[TelAtom | TelShift], ctx: Context, step: int, body_literal: int) -> None:
    """
    Add a rule for the given clause.

    Atoms are added to the head of the rule and shifted formulas to its body.
    """
    head = []
    body = [body_literal]
    for lit in clause:
        match lit:
            case TelAtom(positive, name, arguments):
                sym = Function(ctx.lib, name, [*arguments, Number(ctx.lib, step)], positive)
                atom = ctx.symbols.get(sym)
                if atom is not None:
                    head.append(atom.literal)
            case TelShift(lhs, rhs):
                formula = head_formula_to_body_formula(rhs, ctx.add_formula)
                if lhs != 0:
                    shift = bd.Next if lhs > 0 else bd.Previous
                    formula = ctx.add_formula(shift(formula, abs(lhs), False))
                body.append(ctx.add_formula(bd.Negation(formula)).translate(ctx, step))
    ctx.backend.rule(head, body)


class HeadFormula(Formula):
    """
    A temporal formula in a rule head.
    """

    def __init__(self, timestep: int, formula: HeadNode, literal: int) -> None:
        """
        Initialize the formula.

        Args:
            timestep: The step the formula refers to.
            formula: The formula.
            literal: The literal of the theory atom.
        """
        self._formula = formula
        self._timestep = timestep
        self._literal = literal

    @property
    def _rep(self) -> tuple[str, int, str]:
        """
        The unique representation of the formula.
        """
        return ("head", self._timestep, self._formula._rep)

    def translate(self, ctx: Context, step: int) -> None:
        """
        Translate the formula at the given step.

        The formula is first shifted so that everything not referring to the
        current step is double negated. Then the formula is unfolded into
        clauses, which are added as rules. Negated subformulas are moved into
        rule bodies.

        Possible future optimizations:

        - There can be no more derivations if all next operators have been
          unpacked and no inductive temporal operator has been unpacked.
        - Subformulas not referring to a positive atom can be preceded by
          double negation and do not have to be unpacked at all.
        - To make the translation practical, formulas should be factored to
          become more compact. The current proof-of-concept translation does
          not pay much attention to this.
        """
        for clause in unfold_formula(shift_formula(self._formula, step - self._timestep)):
            translate_clause(clause, ctx, step, self._literal)
        ctx.add_todo(self, step + 1)

    def __str__(self) -> str:
        """
        Return the string representation of the formula.
        """
        return f"{self._formula}@{self._timestep}"

    def __repr__(self) -> str:
        """
        Return a representation of the formula.
        """
        return f"HeadFormula({self._timestep!r},{self._formula!r})"


def translate_formula(lib: Library, atom: TheoryAtom, add_formula: AddFormula) -> HeadFormula:
    """
    Convert the given head theory atom into a head formula.

    Raises:
        RuntimeError: If the theory atom does not represent a head formula.
    """
    clause = []
    for x in atom.elements:
        if x.condition or len(x.tuple) != 1:
            raise RuntimeError(f"invalid temporal formula: {atom}")
        clause.append(create_formula(lib, x.tuple[0], add_formula))
    formula = clause[0] if len(clause) == 1 else TelClause(clause, False)
    return HeadFormula(atom.name.arguments[0].number, formula, atom.literal)
