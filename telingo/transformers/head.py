"""
Transformation of temporal formulas in rule heads into theory atoms plus
auxiliary rules.
"""

from functools import singledispatch, singledispatchmethod
from numbers import Number as _NumberT
from operator import itemgetter

from clingo.ast.body import BodySimpleLiteral
from clingo.ast.head import HeadConditionalLiteral, HeadDisjunction, HeadTheoryAtom
from clingo.ast.literals import LiteralComparison, LiteralSymbolic, Relation, RightGuard, Sign
from clingo.ast.statements import StatementRule
from clingo.ast.terms import (
    ArgumentTuple,
    BinaryOperator,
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
    TheoryTermFunction,
    TheoryTermSymbolic,
    TheoryTermTuple,
    TheoryTermUnparsed,
    TheoryTermVariable,
    TheoryTupleType,
)
from clingo.core import Library, Location
from clingo.symbol import Number, Supremum, SymbolType

from .transformer import Transformer, external, g_time_parameter_name, str_location, time_term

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


def _function(lib: Library, loc: Location, name: str, arguments) -> TermFunction:
    """
    Create a function term with a single argument tuple.
    """
    return TermFunction(lib, loc, name, [ArgumentTuple(lib, arguments)])


def _literal(lib: Library, loc: Location, atom, sign: Sign = Sign.NoSign) -> LiteralSymbolic:
    """
    Create a symbolic literal for the given atom.
    """
    return LiteralSymbolic(lib, loc, sign, atom)


def _is_number(term) -> bool:
    return isinstance(term, TermSymbolic) and term.symbol.type == SymbolType.Number


def _invalid_head(x):
    return RuntimeError(f"invalid temporal formula in rule head: {str_location(x.location)}")


# {{{1 intervals


class Interval:
    """
    A half-open interval [left, right).
    """

    def __init__(self, left, right):
        self.left = left
        self.right = right

    def before(self, other: "Interval") -> bool:
        return self.right < other.left

    def union(self, other: "Interval") -> None:
        self.left = min(self.left, other.left)
        self.right = max(self.right, other.right)

    def empty(self) -> bool:
        return self.left >= self.right

    def __repr__(self):
        return f"({self.left!r},{self.right!r})"

    def __str__(self):
        return f"[{self.left},{self.right})"


class IntervalSet:
    """
    A set of disjoint intervals.
    """

    def __init__(self, elements=()):
        self._elements: list[Interval] = []
        for x in elements:
            self.add(x)

    def __len__(self):
        return len(self._elements)

    def add(self, x) -> None:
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

    def __iter__(self):
        for x in self._elements:
            yield x.left, x.right

    def __contains__(self, x) -> bool:
        y = Interval(x[0], x[1])
        if y.empty():
            return True

        i = 0
        while i < len(self) and self._elements[i].before(y):
            i += 1

        return i < len(self) and self._elements[i].left <= y.left and y.right <= self._elements[i].right

    def __repr__(self):
        return f"IntervalSet({self._elements!r})"

    def __str__(self):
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
    table = {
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

    def __init__(self, lib: Library):
        self._lib = lib
        self._stack = []

    @classmethod
    def is_operator(cls, name: str) -> bool:
        """
        Check whether the given name is a unary or binary operator.
        """
        return (name, cls.binary) in cls.table or (name, cls.unary) in cls.table

    def _check(self, operator: str) -> bool:
        """
        Returns true if the stack has to be reduced because the precedence of
        the given binary operator is lower than the preceeding operator on the
        stack.
        """
        if len(self._stack) < 2:
            return False
        priority, associativity = self.table[(operator, self.binary)]
        previous_priority = self.table[self._stack[-2]][0]
        return previous_priority > priority or (previous_priority == priority and associativity)

    def _reduce(self) -> None:
        """
        Combines the last unary or binary term on the stack.
        """
        b = self._stack.pop()
        operator, unary = self._stack.pop()
        if unary:
            self._stack.append(TheoryTermFunction(self._lib, b.location, operator, [b]))
        else:
            a = self._stack.pop()
            loc = Location(a.location.begin, b.location.end)
            self._stack.append(TheoryTermFunction(self._lib, loc, operator, [a, b]))

    def parse(self, x: TheoryTermUnparsed):
        """
        Parses the given unparsed term, replacing it by nested theory
        functions.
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


def parse_raw_formula(lib: Library, x: TheoryTermUnparsed):
    """
    Turns the given unparsed term into a theory term.
    """
    return TheoryParser(lib).parse(x)


# {{{1 theory_term -> term


class TheoryTermToTermTransformer:
    """
    Transforms a theory term into a plain term.
    """

    def __init__(self, lib: Library):
        self.lib = lib

    @singledispatchmethod
    def __call__(self, x):
        raise RuntimeError(f"invalid term: {str_location(x.location)}")

    @__call__.register
    def _(self, x: TheoryTermSymbolic):
        return TermSymbolic(self.lib, x.location, x.symbol)

    @__call__.register
    def _(self, x: TheoryTermVariable):
        return TermVariable(self.lib, x.location, x.name, x.anonymous)

    @__call__.register
    def _(self, x: TheoryTermTuple):
        """
        Theory term tuples are mapped to term tuples.
        """
        if x.tuple_type != TheoryTupleType.Tuple:
            raise RuntimeError(f"invalid term: {str_location(x.location)}")
        return TermTuple(self.lib, x.location, [ArgumentTuple(self.lib, [self(a) for a in x.arguments])])

    @__call__.register
    def _(self, x: TheoryTermFunction):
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
    def _(self, x: TheoryTermUnparsed):
        """
        Unparsed term are first parsed and then transformed.
        """
        return self(parse_raw_formula(self.lib, x))


def theory_term_to_term(lib: Library, x):
    """
    Convert the given theory term into a term.
    """
    return TheoryTermToTermTransformer(lib)(x)


# {{{1 theory_term -> atom


class TheoryTermToAtomTransformer:
    """
    Turns the given theory term into an atom (represented as a term).
    """

    def __init__(self, lib: Library):
        self.lib = lib

    def _atom(self, location: Location, positive: bool, name: str, arguments):
        """
        Helper function to create an atom with a time parameter.
        """
        ret = _function(self.lib, location, name, [*arguments, time_term(self.lib, location)])
        if not positive:
            ret = TermUnaryOperation(self.lib, location, UnaryOperator.Minus, ret)
        return ret

    @singledispatchmethod
    def __call__(self, x, positive: bool):
        raise _invalid_head(x)

    @__call__.register
    def _(self, x: TheoryTermSymbolic, positive: bool):
        """
        Maps functions to atoms.
        """
        symbol = x.symbol
        if symbol.type == SymbolType.Function and symbol.name:
            args = [TermSymbolic(self.lib, x.location, a) for a in symbol.arguments]
            return self._atom(x.location, positive == symbol.is_positive, symbol.name, args)
        raise _invalid_head(x)

    @__call__.register
    def _(self, x: TheoryTermFunction, positive: bool):
        """
        Maps theory functions to atoms.

        If the function name refers to a temporal operator, an exception is
        thrown.
        """
        if x.name == "-":
            return self(x.arguments[0], not positive)
        if TheoryParser.is_operator(x.name):
            raise RuntimeError(f"invalid term: {str_location(x.location)}")
        return self._atom(x.location, positive, x.name, [theory_term_to_term(self.lib, a) for a in x.arguments])

    @__call__.register
    def _(self, x: TheoryTermUnparsed, positive: bool):
        """
        Unparsed terms are first parsed and then transformed.
        """
        return self(parse_raw_formula(self.lib, x), positive)


def theory_term_to_atom(lib: Library, x, positive: bool = True):
    """
    Convert the given theory term into an atom.
    """
    return TheoryTermToAtomTransformer(lib)(x, positive)


# {{{1 theory transformers


class TheoryAtomTransformer:
    """
    Transforms a head theory atom to be processed further, collecting the
    atoms occurring in it together with the ranges of time points they refer
    to.
    """

    def __init__(self, lib: Library, atoms: list):
        self.lib = lib
        self._atoms = atoms

    def _add_atom(self, x, rng) -> None:
        self._atoms.append((theory_term_to_atom(self.lib, x), rng))

    def _add_range(self, location: Location, rng, left, right):
        lib = self.lib

        def add(a, b):
            if a == 0:
                return b
            if b == 0:
                return a
            if a == float("inf") or b == float("inf"):
                return float("inf")
            if isinstance(a, _NumberT) and isinstance(b, _NumberT):
                return a + b
            lhs = TermSymbolic(lib, location, Number(lib, a)) if isinstance(a, _NumberT) else a
            rhs = TermSymbolic(lib, location, Number(lib, b)) if isinstance(b, _NumberT) else b
            return TermBinaryOperation(lib, location, lhs, BinaryOperator.Plus, rhs)

        return add(left, rng[0]), add(right, rng[1])

    @singledispatchmethod
    def __call__(self, x, rng):
        raise _invalid_head(x)

    @__call__.register
    def _(self, x: TheoryTermSymbolic, rng):
        self._add_atom(x, rng)
        return x

    @__call__.register
    def _(self, x: TheoryTermUnparsed, rng):
        """
        Unparsed terms are first parsed and then transformed.
        """
        return self(parse_raw_formula(self.lib, x), rng)

    @__call__.register
    def _(self, x: TheoryTermFunction, rng):
        """
        Transforms the given theory function into a temporal formula.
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
            if lhs is None:
                shift = 1
            else:
                shift = theory_term_to_term(self.lib, lhs)
                if _is_number(shift):
                    shift = shift.symbol.number
            rhs = self(rhs, self._add_range(x.location, rng, shift, shift))
            args = [rhs] if lhs is None else [lhs, rhs]
        elif x.name == "&" and lhs is None:
            if (not isinstance(rhs, TheoryTermSymbolic) or rhs.symbol.type != SymbolType.Function
                    or rhs.symbol.arguments or rhs.symbol.name not in g_tel_keywords):
                raise _invalid_head(x)
        else:
            rng_left, rng_right = rng, rng
            if x.name in (">?", ">*", ">>"):
                rng_left = self._add_range(x.location, rng, 0, float("inf"))
                rng_right = rng_left
            elif x.name in (";>", ";>:"):
                rng_right = self._add_range(x.location, rng, 1, 1)
            if is_binary:
                lhs = self(lhs, rng_left)
            rhs = self(rhs, rng_right)
            args = [rhs] if lhs is None else [lhs, rhs]

        return x if args is None else x.update(self.lib, arguments=args)

    def element(self, x: TheoryAtomElement) -> TheoryAtomElement:
        """
        Transforms one elementary theory element without condition into a
        formula.
        """
        # NOTE: in principle this condition can be relaxed...
        if len(x.tuple) != 1 or len(x.condition) != 0:
            raise _invalid_head(x)
        return x.update(self.lib, tuple=[self(x.tuple[0], (0, 0))])

    def atom(self, x: HeadTheoryAtom) -> HeadTheoryAtom:
        """
        Transforms the given theory atom to be processed further.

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


def transform_theory_atom(lib: Library, x: HeadTheoryAtom):
    """
    Transforms the given theory atom.

    Returns the transformed atom and a list of pairs of ranges and atoms that
    can be derived within the ranges.
    """
    atoms = []
    atom = TheoryAtomTransformer(lib, atoms).atom(x)

    # maps atoms to a set of numeric ranges
    numeric = {}
    # maps ranges to a set of symbolic ranges
    other = {}

    # add to symbolic ranges converting numeric ranges
    def add(atm, lhs, rhs):
        if isinstance(lhs, _NumberT):
            lhs = TermSymbolic(lib, atom.location, Number(lib, lhs))
        if rhs == float("inf"):
            rhs = TermSymbolic(lib, atom.location, Supremum)
        elif isinstance(rhs, _NumberT):
            rhs = TermSymbolic(lib, atom.location, Number(lib, rhs))

        rng = (lhs, rhs)
        other.setdefault(rng, (rng, {}))[1].setdefault(atm, atm)

    # split into numeric and symbolic ranges
    for atm, (lhs, rhs) in atoms:
        if isinstance(lhs, _NumberT) and isinstance(rhs, _NumberT):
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


def get_variables(lib: Library, x) -> list[TermVariable]:
    """
    Gets all variables in a formula sorted by name.
    """
    variables = {}

    @singledispatch
    def collect(node):
        node.visit(collect)

    @collect.register
    def _(node: TermVariable | TheoryTermVariable):
        variables[node.name] = TermVariable(lib, node.location, node.name)

    collect(x)
    return [val for _, val in sorted(variables.items(), key=itemgetter(0))]


# {{{1 transform_head


class HeadTransformer:
    """
    Transforms temporal formulas in rule heads.
    """

    def __init__(self, lib: Library):
        self.lib = lib
        self._num_aux = 0
        self.signatures: set[tuple[str, int]] = set()
        """Signatures of auxiliary predicates introduced by the transformation."""

    def _aux_atom(self, location: Location, variables, inc: int = 1):
        self._num_aux += inc
        name = f"__aux_{self._num_aux - 1}"
        self.signatures.add((name, len(variables)))
        return _literal(self.lib, location, _function(self.lib, location, name, variables))

    def transform(self, atom: HeadTheoryAtom):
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

        rules = [
            external(lib, loc, false, []),
            StatementRule(lib, loc, atom, [BodySimpleLiteral(lib, aux)]),
        ]

        if ranges:
            elems = []
            diff = TermBinaryOperation(lib, loc, param, BinaryOperator.Minus, shift)
            for (lhs, rhs), heads in ranges:
                cond = []
                if not _is_number(lhs) or lhs.symbol.number > 0:
                    cond.append(LiteralComparison(lib, loc, Sign.NoSign, lhs, [RightGuard(lib, Relation.LessEqual, diff)]))
                if not isinstance(rhs, TermSymbolic) or rhs.symbol.type != SymbolType.Supremum:
                    cond.append(LiteralComparison(lib, loc, Sign.NoSign, diff, [RightGuard(lib, Relation.LessEqual, rhs)]))
                elems.extend(HeadConditionalLiteral(lib, loc, _literal(lib, loc, head), cond) for head in heads)

            body = [BodySimpleLiteral(lib, saux), BodySimpleLiteral(lib, _literal(lib, loc, false))]
            rules.append(StatementRule(lib, loc, HeadDisjunction(lib, loc, elems), body))

        return aux, rules
