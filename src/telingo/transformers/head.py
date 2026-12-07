"""
Transformation of temporal formulas in rule heads.

Formulas are turned into theory atoms plus auxiliary rules.
"""

from collections.abc import Iterable, Iterator, Sequence
from functools import singledispatch, singledispatchmethod
from operator import itemgetter
from typing import Any, ClassVar, TypeAlias, TypeGuard

from clingo.ast.body import BodySimpleLiteral
from clingo.ast.head import HeadConditionalLiteral, HeadDisjunction, HeadTheoryAtom
from clingo.ast.literals import LiteralComparison, LiteralSymbolic, Relation, RightGuard, Sign
from clingo.ast.statements import Statement, StatementRule
from clingo.ast.terms import (
    ArgumentTuple,
    BinaryOperator,
    Term,
    TermBinaryOperation,
    TermFunction,
    TermSymbolic,
    TermTuple,
    TermUnaryOperation,
    TermVariable,
    UnaryOperator,
)
from clingo.ast.theory import (
    TheoryAtomElement,
    TheoryTerm,
    TheoryTermFunction,
    TheoryTermSymbolic,
    TheoryTermTuple,
    TheoryTermUnparsed,
    TheoryTermVariable,
    TheoryTupleType,
)
from clingo.core import Library, Location
from clingo.symbol import Number, Supremum, SymbolType

from .transformer import external, str_location, time_term

__all__ = [
    "HeadTransformer",
    "Interval",
    "IntervalSet",
    "TheoryParser",
    "get_variables",
    "parse_raw_formula",
    "theory_term_to_atom",
    "theory_term_to_term",
    "transform_theory_atom",
]

g_tel_false_atom = "__false"
g_tel_keywords = ["true", "false", "final", "initial"]
g_tel_shift_variable = "__S"

Bound: TypeAlias = int | float | Term
"""A bound of a range of time points (`float` is used for infinity)."""
Range: TypeAlias = tuple[Bound, Bound]
"""A range of time points."""


def _function(lib: Library, loc: Location, name: str, arguments: Sequence[Term]) -> TermFunction:
    """
    Create a function term with a single argument tuple.
    """
    return TermFunction(lib, loc, name, [ArgumentTuple(lib, arguments)])


def _literal(lib: Library, loc: Location, atom: Term, sign: Sign = Sign.NoSign) -> LiteralSymbolic:
    """
    Create a symbolic literal for the given atom.
    """
    return LiteralSymbolic(lib, loc, sign, atom)


def _is_number(term: object) -> TypeGuard[TermSymbolic]:
    """
    Check whether the given term is a numeric symbol.
    """
    return isinstance(term, TermSymbolic) and term.symbol.type == SymbolType.Number


def _invalid_head(x: Any) -> RuntimeError:
    """
    Create an error for an invalid formula in a rule head.
    """
    return RuntimeError(f"invalid temporal formula in rule head: {str_location(x.location)}")


# {{{1 intervals


class Interval:
    """
    A half-open interval [left, right).
    """

    def __init__(self, left: float, right: float) -> None:
        """
        Create the interval [left, right).
        """
        self.left = left
        self.right = right

    def before(self, other: "Interval") -> bool:
        """
        Check whether this interval ends before the other one starts.
        """
        return self.right < other.left

    def union(self, other: "Interval") -> None:
        """
        Extend this interval to also cover the other one.
        """
        self.left = min(self.left, other.left)
        self.right = max(self.right, other.right)

    def empty(self) -> bool:
        """
        Check whether the interval is empty.
        """
        return self.left >= self.right

    def __repr__(self) -> str:
        """
        Return a representation of the interval.
        """
        return f"({self.left!r},{self.right!r})"

    def __str__(self) -> str:
        """
        Return the interval in mathematical notation.
        """
        return f"[{self.left},{self.right})"


class IntervalSet:
    """
    A set of disjoint intervals.
    """

    def __init__(self, elements: Iterable[tuple[float, float]] = ()) -> None:
        """
        Create an interval set from the given pairs of bounds.
        """
        self._elements: list[Interval] = []
        for x in elements:
            self.add(x)

    def __len__(self) -> int:
        """
        Return the number of disjoint intervals.
        """
        return len(self._elements)

    def add(self, x: tuple[float, float]) -> None:
        """
        Add the interval [x[0], x[1]) merging overlapping intervals.
        """
        y = Interval(x[0], x[1])
        if not y.empty():
            i = 0
            while i < len(self) and self._elements[i].before(y):
                i += 1

            j = i
            while j < len(self) and not y.before(self._elements[j]):
                y.union(self._elements[j])
                j += 1

            if i == j:
                self._elements.insert(i, y)
            else:
                self._elements[i:j] = (y,)

    def __iter__(self) -> Iterator[tuple[float, float]]:
        """
        Iterate over the bounds of the intervals.
        """
        for x in self._elements:
            yield x.left, x.right

    def __contains__(self, x: tuple[float, float]) -> bool:
        """
        Check whether the interval [x[0], x[1]) is contained in the set.
        """
        y = Interval(x[0], x[1])
        if y.empty():
            return True

        i = 0
        while i < len(self) and self._elements[i].before(y):
            i += 1

        return i < len(self) and self._elements[i].left <= y.left and y.right <= self._elements[i].right

    def __repr__(self) -> str:
        """
        Return a representation of the interval set.
        """
        return f"IntervalSet({self._elements!r})"

    def __str__(self) -> str:
        """
        Return the interval set in mathematical notation.
        """
        return "{{{}}}".format(",".join(str(x) for x in self._elements))


# {{{1 parse_raw_formula


class TheoryParser:
    """
    Parser for temporal formulas.

    Constants:
    unary  -- Boolean to mark unary operators.
    binary -- Boolean to mark binary operators.
    left   -- Boolean to mark left associativity.
    right  -- Boolean to mark right associativity.
    """

    unary, binary = True, False
    left, right = True, False
    table: ClassVar[dict[tuple[str, bool], tuple[int, bool | None]]] = {
        ("&", unary): (7, None),
        ("-", unary): (7, None),
        ("+", binary): (6, left),
        ("-", binary): (6, left),
        ("~", unary): (5, None),
        (">", unary): (5, None),
        (">", binary): (5, right),
        (">:", unary): (5, None),
        (">:", binary): (5, right),
        (">?", unary): (5, None),
        (">*", unary): (5, None),
        (">>", unary): (5, None),
        (">*", binary): (4, left),
        (">?", binary): (4, left),
        ("&", binary): (3, left),
        ("|", binary): (2, left),
        (";>", binary): (0, right),
        (";>:", binary): (0, right),
    }

    def __init__(self, lib: Library) -> None:
        """
        Create a parser storing terms in the given library.
        """
        self._lib = lib
        self._stack: list[Any] = []

    @classmethod
    def is_operator(cls, name: str) -> bool:
        """
        Check whether the given name is a unary or binary operator.
        """
        return (name, cls.binary) in cls.table or (name, cls.unary) in cls.table

    def _check(self, operator: str) -> bool:
        """
        Check whether the stack has to be reduced.

        This is the case if the precedence of the given binary operator is
        lower than the preceding operator on the stack.
        """
        if len(self._stack) < 2:
            return False
        priority, associativity = self.table[(operator, self.binary)]
        previous_priority = self.table[self._stack[-2]][0]
        return previous_priority > priority or (previous_priority == priority and bool(associativity))

    def _reduce(self) -> None:
        """
        Combine the last unary or binary term on the stack.
        """
        b = self._stack.pop()
        operator, unary = self._stack.pop()
        if unary:
            self._stack.append(TheoryTermFunction(self._lib, b.location, operator, [b]))
        else:
            a = self._stack.pop()
            loc = Location(a.location.begin, b.location.end)
            self._stack.append(TheoryTermFunction(self._lib, loc, operator, [a, b]))

    def parse(self, x: TheoryTermUnparsed) -> TheoryTerm:
        """
        Parse the given unparsed term into nested theory functions.
        """
        self._stack.clear()
        unary = True
        for element in x.elements:
            for operator in element.operators:
                if (operator, unary) not in self.table:
                    raise RuntimeError(f"invalid operator in temporal formula: {str_location(x.location)}")
                while not unary and self._check(operator):
                    self._reduce()
                self._stack.append((operator, unary))
                unary = True
            self._stack.append(element.term)
            unary = False
        while len(self._stack) > 1:
            self._reduce()
        return self._stack[0]


def parse_raw_formula(lib: Library, x: TheoryTermUnparsed) -> TheoryTerm:
    """
    Turn the given unparsed term into a theory term.
    """
    return TheoryParser(lib).parse(x)


# {{{1 theory_term -> term


class TheoryTermToTermTransformer:
    """
    Transforms a theory term into a plain term.
    """

    def __init__(self, lib: Library) -> None:
        """
        Create a transformer storing terms in the given library.
        """
        self.lib = lib

    @singledispatchmethod
    def __call__(self, x: Any) -> Term:
        """
        Transform the given theory term into a term.
        """
        raise RuntimeError(f"invalid term: {str_location(x.location)}")

    @__call__.register
    def _(self, x: TheoryTermSymbolic) -> Term:
        return TermSymbolic(self.lib, x.location, x.symbol)

    @__call__.register
    def _(self, x: TheoryTermVariable) -> Term:
        return TermVariable(self.lib, x.location, x.name, x.anonymous)

    @__call__.register
    def _(self, x: TheoryTermTuple) -> Term:
        """
        Theory term tuples are mapped to term tuples.
        """
        if x.tuple_type != TheoryTupleType.Tuple:
            raise RuntimeError(f"invalid term: {str_location(x.location)}")
        return TermTuple(self.lib, x.location, [ArgumentTuple(self.lib, [self(a) for a in x.arguments])])

    @__call__.register
    def _(self, x: TheoryTermFunction) -> Term:
        """
        Theory functions are mapped to functions.

        If the function name refers to a temporal operator, an exception is
        thrown.
        """
        lib, loc = self.lib, x.location
        if x.name == "-" and len(x.arguments) == 1:
            rhs = self(x.arguments[0])
            if _is_number(rhs):
                return TermSymbolic(lib, loc, Number(lib, -rhs.symbol.number))
            return TermUnaryOperation(lib, loc, UnaryOperator.Minus, rhs)
        if x.name in ("+", "-") and len(x.arguments) == 2:
            lhs = self(x.arguments[0])
            rhs = self(x.arguments[1])
            if _is_number(lhs) and _is_number(rhs):
                a, b = lhs.symbol.number, rhs.symbol.number
                return TermSymbolic(lib, loc, Number(lib, a + b if x.name == "+" else a - b))
            op = BinaryOperator.Plus if x.name == "+" else BinaryOperator.Minus
            return TermBinaryOperation(lib, loc, lhs, op, rhs)
        if TheoryParser.is_operator(x.name):
            raise RuntimeError(f"invalid term: {str_location(loc)}")
        return _function(lib, loc, x.name, [self(a) for a in x.arguments])

    @__call__.register
    def _(self, x: TheoryTermUnparsed) -> Term:
        """
        Unparsed term are first parsed and then transformed.
        """
        return self(parse_raw_formula(self.lib, x))


def theory_term_to_term(lib: Library, x: TheoryTerm) -> Term:
    """
    Convert the given theory term into a term.
    """
    return TheoryTermToTermTransformer(lib)(x)


# {{{1 theory_term -> atom


class TheoryTermToAtomTransformer:
    """
    Turns the given theory term into an atom (represented as a term).
    """

    def __init__(self, lib: Library) -> None:
        """
        Create a transformer storing terms in the given library.
        """
        self.lib = lib

    def _atom(self, location: Location, positive: bool, name: str, arguments: Sequence[Term]) -> Term:
        """
        Create an atom with a time parameter.
        """
        ret: Term = _function(self.lib, location, name, [*arguments, time_term(self.lib, location)])
        if not positive:
            ret = TermUnaryOperation(self.lib, location, UnaryOperator.Minus, ret)
        return ret

    @singledispatchmethod
    def __call__(self, x: Any, _positive: bool) -> Term:
        """
        Transform the given theory term into an atom.
        """
        raise _invalid_head(x)

    @__call__.register
    def _(self, x: TheoryTermSymbolic, positive: bool) -> Term:
        """
        Map functions to atoms.
        """
        symbol = x.symbol
        if symbol.type == SymbolType.Function and symbol.name:
            args = [TermSymbolic(self.lib, x.location, a) for a in symbol.arguments]
            return self._atom(x.location, positive == symbol.is_positive, symbol.name, args)
        raise _invalid_head(x)

    @__call__.register
    def _(self, x: TheoryTermFunction, positive: bool) -> Term:
        """
        Map theory functions to atoms.

        If the function name refers to a temporal operator, an exception is
        thrown.
        """
        if x.name == "-":
            return self(x.arguments[0], not positive)
        if TheoryParser.is_operator(x.name):
            raise RuntimeError(f"invalid term: {str_location(x.location)}")
        return self._atom(x.location, positive, x.name, [theory_term_to_term(self.lib, a) for a in x.arguments])

    @__call__.register
    def _(self, x: TheoryTermUnparsed, positive: bool) -> Term:
        """
        Unparsed terms are first parsed and then transformed.
        """
        return self(parse_raw_formula(self.lib, x), positive)


def theory_term_to_atom(lib: Library, x: TheoryTerm, positive: bool = True) -> Term:
    """
    Convert the given theory term into an atom.
    """
    return TheoryTermToAtomTransformer(lib)(x, positive)


# {{{1 theory transformers


class TheoryAtomTransformer:
    """
    Transforms a head theory atom to be processed further.

    It collects the atoms occurring in the theory atom together with the
    ranges of time points they refer to.
    """

    def __init__(self, lib: Library, atoms: list[tuple[Term, Range]]) -> None:
        """
        Create a transformer collecting atoms with their ranges in a list.
        """
        self.lib = lib
        self._atoms = atoms

    def _add_atom(self, x: TheoryTerm, rng: Range) -> None:
        """
        Add the atom for the given theory term with its range.
        """
        self._atoms.append((theory_term_to_atom(self.lib, x), rng))

    def _add_range(self, location: Location, rng: Range, left: Bound, right: Bound) -> Range:
        """
        Shift the given range by the given bounds.
        """
        lib = self.lib

        def add(a: Bound, b: Bound) -> Bound:
            if a == 0:
                return b
            if b == 0:
                return a
            if a == float("inf") or b == float("inf"):
                return float("inf")
            if isinstance(a, int | float) and isinstance(b, int | float):
                return a + b
            lhs = TermSymbolic(lib, location, Number(lib, int(a))) if isinstance(a, int | float) else a
            rhs = TermSymbolic(lib, location, Number(lib, int(b))) if isinstance(b, int | float) else b
            return TermBinaryOperation(lib, location, lhs, BinaryOperator.Plus, rhs)

        return add(left, rng[0]), add(right, rng[1])

    @singledispatchmethod
    def __call__(self, x: Any, _rng: Range) -> TheoryTerm:
        """
        Transform the given theory term collecting atoms and their ranges.
        """
        raise _invalid_head(x)

    @__call__.register
    def _(self, x: TheoryTermSymbolic, rng: Range) -> TheoryTerm:
        self._add_atom(x, rng)
        return x

    @__call__.register
    def _(self, x: TheoryTermUnparsed, rng: Range) -> TheoryTerm:
        """
        Unparsed terms are first parsed and then transformed.
        """
        return self(parse_raw_formula(self.lib, x), rng)

    @__call__.register
    def _(self, x: TheoryTermFunction, rng: Range) -> TheoryTerm:
        """
        Transform the given theory function into a temporal formula.
        """
        is_binary = (x.name, TheoryParser.binary) in TheoryParser.table and len(x.arguments) == 2
        is_unary = (x.name, TheoryParser.unary) in TheoryParser.table and len(x.arguments) == 1
        if not is_unary and not is_binary:
            self._add_atom(x, rng)
            return x
        if x.name == "-":
            self._add_atom(x, rng)
            return x
        if x.name == "~":
            return x

        lhs = None if is_unary else x.arguments[0]
        rhs = x.arguments[0 if is_unary else 1]
        args = None

        if x.name in (">", ">:"):
            shift: Bound = 1
            if lhs is not None:
                shift = theory_term_to_term(self.lib, lhs)
                if _is_number(shift):
                    shift = shift.symbol.number
            rhs = self(rhs, self._add_range(x.location, rng, shift, shift))
            args = [rhs] if lhs is None else [lhs, rhs]
        elif x.name == "&" and lhs is None:
            if (
                not isinstance(rhs, TheoryTermSymbolic)
                or rhs.symbol.type != SymbolType.Function
                or rhs.symbol.arguments
                or rhs.symbol.name not in g_tel_keywords
            ):
                raise _invalid_head(x)
        else:
            rng_left, rng_right = rng, rng
            if x.name in (">?", ">*", ">>"):
                rng_left = self._add_range(x.location, rng, 0, float("inf"))
                rng_right = rng_left
            elif x.name in (";>", ";>:"):
                rng_right = self._add_range(x.location, rng, 1, 1)
            if lhs is not None:
                lhs = self(lhs, rng_left)
            rhs = self(rhs, rng_right)
            args = [rhs] if lhs is None else [lhs, rhs]

        return x if args is None else x.update(self.lib, arguments=args)

    def element(self, x: TheoryAtomElement) -> TheoryAtomElement:
        """
        Transform a theory element without condition into a formula.
        """
        # NOTE: in principle this condition can be relaxed...
        if len(x.tuple) != 1 or len(x.condition) != 0:
            raise _invalid_head(x)
        return x.update(self.lib, tuple=[self(x.tuple[0], (0, 0))])

    def atom(self, x: HeadTheoryAtom) -> HeadTheoryAtom:
        """
        Transform the given theory atom to be processed further.

        The theory atom is renamed from tel to __tel_head(__t).
        """
        if x.right is not None:
            raise _invalid_head(x)
        loc = x.name.location
        return x.update(
            self.lib,
            name=_function(self.lib, loc, "__tel_head", [time_term(self.lib, loc)]),
            elements=[self.element(elem) for elem in x.elements],
        )


def transform_theory_atom(
    lib: Library, x: HeadTheoryAtom
) -> tuple[HeadTheoryAtom, list[tuple[tuple[Term, Term], list[Term]]]]:
    """
    Transform the given theory atom.

    Returns the transformed atom and a list of pairs of ranges and atoms that
    can be derived within the ranges.
    """
    atoms: list[tuple[Term, Range]] = []
    atom = TheoryAtomTransformer(lib, atoms).atom(x)

    # maps atoms to a set of numeric ranges
    numeric: dict[Term, tuple[Term, IntervalSet]] = {}
    # maps ranges to a set of symbolic ranges
    other: dict[tuple[Term, Term], tuple[tuple[Term, Term], dict[Term, Term]]] = {}

    # add to symbolic ranges converting numeric ranges
    def add(atm: Term, lhs: Bound, rhs: Bound) -> None:
        if isinstance(lhs, int | float):
            lhs = TermSymbolic(lib, atom.location, Number(lib, int(lhs)))
        if rhs == float("inf"):
            rhs = TermSymbolic(lib, atom.location, Supremum)
        elif isinstance(rhs, int | float):
            rhs = TermSymbolic(lib, atom.location, Number(lib, int(rhs)))

        rng = (lhs, rhs)
        other.setdefault(rng, (rng, {}))[1].setdefault(atm, atm)

    # split into numeric and symbolic ranges
    for atm, (lhs, rhs) in atoms:
        if isinstance(lhs, int | float) and isinstance(rhs, int | float):
            numeric.setdefault(atm, (atm, IntervalSet()))[1].add((lhs, rhs + 1))
        else:
            add(atm, lhs, rhs)

    # add combined numeric ranges as symbolic ranges
    for atm, rngs in numeric.values():
        for lhs, rhs in rngs:
            add(atm, lhs, rhs - 1)

    # flatten symbolic ranges into a list
    ranges = []
    for _, (rng, rng_atoms) in sorted(other.items(), key=itemgetter(0)):
        ranges.append((rng, [atm for _, atm in sorted(rng_atoms.items(), key=itemgetter(0))]))

    return atom, ranges


# {{{1 get_variables


def get_variables(lib: Library, x: Any) -> list[TermVariable]:
    """
    Get all variables in a formula sorted by name.
    """
    variables: dict[str, TermVariable] = {}

    @singledispatch
    def collect(node: Any) -> None:
        node.visit(collect)

    @collect.register
    def _(node: TermVariable | TheoryTermVariable) -> None:
        variables[node.name] = TermVariable(lib, node.location, node.name)

    collect(x)
    return [val for _, val in sorted(variables.items(), key=itemgetter(0))]


# {{{1 transform_head


class HeadTransformer:
    """
    Transforms temporal formulas in rule heads.
    """

    def __init__(self, lib: Library) -> None:
        """
        Create a transformer storing terms in the given library.
        """
        self.lib = lib
        self._num_aux = 0
        self.signatures: set[tuple[str, int]] = set()
        """Signatures of auxiliary predicates introduced by the transformation."""

    def _aux_atom(self, location: Location, variables: Sequence[Term], inc: int = 1) -> LiteralSymbolic:
        """
        Create an auxiliary atom over the given variables.
        """
        self._num_aux += inc
        name = f"__aux_{self._num_aux - 1}"
        self.signatures.add((name, len(variables)))
        return _literal(self.lib, location, _function(self.lib, location, name, variables))

    def transform(self, atom: HeadTheoryAtom) -> tuple[LiteralSymbolic, list[Statement]]:
        """
        Transform the given theory atom.

        Returns a literal to replace the atom with and a list of auxiliary
        rules.
        """
        lib = self.lib
        loc = atom.location
        false = _function(lib, loc, g_tel_false_atom, [time_term(lib, loc)])
        self.signatures.add((g_tel_false_atom, 1))
        atom, ranges = transform_theory_atom(lib, atom)
        variables = get_variables(lib, atom)
        param = time_term(lib, loc)
        shift = TermVariable(lib, loc, g_tel_shift_variable)
        aux = self._aux_atom(loc, [*variables, param])
        saux = self._aux_atom(loc, [*variables, shift], inc=0)

        rules: list[Statement] = [
            external(lib, loc, false, []),
            StatementRule(lib, loc, atom, [BodySimpleLiteral(lib, aux)]),
        ]

        if ranges:
            elems = []
            diff = TermBinaryOperation(lib, loc, param, BinaryOperator.Minus, shift)
            for (lhs, rhs), heads in ranges:
                cond = []
                if not _is_number(lhs) or lhs.symbol.number > 0:
                    cond.append(
                        LiteralComparison(lib, loc, Sign.NoSign, lhs, [RightGuard(lib, Relation.LessEqual, diff)])
                    )
                if not isinstance(rhs, TermSymbolic) or rhs.symbol.type != SymbolType.Supremum:
                    cond.append(
                        LiteralComparison(lib, loc, Sign.NoSign, diff, [RightGuard(lib, Relation.LessEqual, rhs)])
                    )
                elems.extend(HeadConditionalLiteral(lib, loc, _literal(lib, loc, head), cond) for head in heads)

            body = [BodySimpleLiteral(lib, saux), BodySimpleLiteral(lib, _literal(lib, loc, false))]
            rules.append(StatementRule(lib, loc, HeadDisjunction(lib, loc, elems), body))

        return aux, rules
