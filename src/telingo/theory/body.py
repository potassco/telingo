"""
Translation of (ground) theory atoms in rule bodies into rules.
"""

from collections.abc import Sequence
from dataclasses import dataclass, field
from functools import reduce
from typing import ClassVar

from clingo.backend import Backend, ExternalType
from clingo.base import TheoryElement, TheoryTerm, TheoryTermType
from clingo.core import Library
from clingo.symbol import Function, Number, Symbol

from .formula import (
    AddFormula,
    Context,
    Formula,
    create_shift,
    create_symbol,
    g_all_operators,
    g_binary_operators,
    g_del_operators,
    g_path_binary_operators,
    g_tel_operators,
    g_unary_operators,
    make_disjunction,
    make_equal,
)
from .path import CheckPath, ChoicePath, KleeneStarPath, Path, SequencePath, SkipPath

__all__ = [
    "Atom",
    "BodyFormula",
    "BooleanConstant",
    "BooleanFormula",
    "BoxFormula",
    "DelFormula",
    "DiamondFormula",
    "Initially",
    "Negation",
    "Next",
    "NumericLiteral",
    "Previous",
    "StepData",
    "TelFormula",
    "TelFormulaN",
    "TelFormulaP",
    "create_atom",
    "create_dynamic_formula",
    "create_formula",
    "create_path",
    "translate_conjunction",
    "translate_elements",
]

# {{{1 base class for body formulas


@dataclass
class StepData:
    """
    Step specific information of a formula.

    Attributes:
        literal: The literal representing the formula.
        literals: All literals equivalent to the formula.
        todo: Literals that have not yet been made equivalent to the
            representative literal.
        done: Whether the translation of the formula is complete.
    """

    literal: int | None = None
    literals: set[int] = field(default_factory=set)
    todo: list[int] = field(default_factory=list)
    done: bool = True

    def add_literal(self, backend: Backend) -> int:
        """
        Set the representative literal.

        Must only be called once. If there are already equivalent literals, one
        of them is chosen as the representative. Otherwise, a fresh literal is
        added via a choice rule.
        """
        assert self.literal is None
        if self.literals:
            self.literal = min(self.literals)
            self.literals.remove(self.literal)
        else:
            self.literal = backend.atom()
            backend.rule([self.literal], [], True)
        return self.literal


class BodyFormula(Formula):
    """
    Base class of all temporal and Boolean formulas occurring in rule bodies.
    """

    def __init__(self, rep: str) -> None:
        """
        Initialize the formula with the given unique representation.
        """
        self._key = rep
        self._data: dict[int, StepData] = {}

    @property
    def _rep(self) -> str:
        """
        The unique representation of the formula.
        """
        return self._key

    def translate(self, ctx: Context, step: int) -> int:
        """
        Translate the formula at the given step.

        Calls `do_translate`, which has to be implemented by subclasses, and
        makes sure that all literals associated with the formula at the given
        step are made equivalent to the representative literal.

        Returns:
            The representative literal.
        """
        data = self._data.setdefault(step, StepData())
        self.do_translate(ctx, step, data)
        assert data.literal is not None
        for atom in data.todo:
            make_equal(ctx.backend, atom, data.literal)
        data.todo.clear()
        return data.literal

    def do_translate(self, ctx: Context, step: int, data: StepData) -> None:
        """
        Translate the formula at the given step storing the result in data.
        """
        raise NotImplementedError

    def add_atom(self, atom: int, step: int) -> None:
        """
        Make the given literal equivalent to the formula at the given step.
        """
        data = self._data.setdefault(step, StepData())
        if atom not in data.literals:
            data.literals.add(atom)
            data.todo.append(atom)


# {{{1 Boolean formulas


class Atom(BodyFormula):
    """
    An atomic formula.
    """

    def __init__(self, name: str, arguments: Sequence[Symbol] = (), positive: bool = True) -> None:
        """
        Initialize the atom with its name, arguments, and classical sign.
        """
        sign = "" if positive else "-"
        rep = f"({sign}{name}({','.join(str(a) for a in arguments)}))"
        if name.startswith("'"):
            raise RuntimeError(f"temporal formulas use < instead of leading primes: {rep}")
        if name.endswith("'"):
            raise RuntimeError(f"temporal formulas use > instead of trailing primes: {rep}")
        super().__init__(rep)
        self._name = name
        self._arguments = arguments
        self._positive = positive

    def do_translate(self, ctx: Context, step: int, data: StepData) -> None:
        """
        Look up the atom at the given step in the symbolic atoms.

        If the atom does not exist, it is false.
        """
        if data.literal is None:
            assert step in range(ctx.horizon + 1)
            sym = Function(ctx.lib, self._name, [*self._arguments, Number(ctx.lib, step)], self._positive)
            sym_atom = ctx.symbols.get(sym)
            data.literal = sym_atom.literal if sym_atom is not None else ctx.false_literal


class NumericLiteral(BodyFormula):
    """
    A formula given by a program literal.
    """

    def __init__(self, literal: int) -> None:
        """
        Initialize the formula with the given program literal.
        """
        super().__init__(f"(#{literal})")
        self._literal = literal

    def do_translate(self, ctx: Context, step: int, data: StepData) -> None:
        """
        Use the program literal.
        """
        if data.literal is None:
            assert step in range(ctx.horizon + 1)
            data.literal = self._literal


class BooleanConstant(BodyFormula):
    """
    A Boolean constant.
    """

    def __init__(self, value: bool) -> None:
        """
        Initialize the formula with the given truth value.
        """
        super().__init__("(&true)" if value else "(&false)")
        self._value = value

    def do_translate(self, ctx: Context, step: int, data: StepData) -> None:
        """
        Use a true or false literal depending on the value.
        """
        if data.literal is None:
            assert step in range(ctx.horizon + 1)
            data.literal = -ctx.false_literal if self._value else ctx.false_literal


class Negation(BodyFormula):
    """
    A (default) negated formula.
    """

    def __init__(self, arg: BodyFormula) -> None:
        """
        Initialize the formula with the formula to negate.
        """
        super().__init__(f"(~{arg._rep})")
        self._arg = arg

    def do_translate(self, ctx: Context, step: int, data: StepData) -> None:
        """
        Use the negated literal of the argument.
        """
        if data.literal is None:
            assert step in range(ctx.horizon + 1)
            data.literal = -self._arg.translate(ctx, step)


class BooleanFormula(BodyFormula):
    """
    A binary Boolean formula.
    """

    def __init__(self, operator: str, lhs: BodyFormula, rhs: BodyFormula) -> None:
        """
        Initialize the formula with its connective and arguments.
        """
        super().__init__(f"({lhs._rep}{operator}{rhs._rep})")
        self._operator = operator
        self._lhs = lhs
        self._rhs = rhs

    def do_translate(self, ctx: Context, step: int, data: StepData) -> None:
        """
        Add a literal for the formula with clauses depending on the connective.
        """
        if data.literal is None:
            assert step in range(ctx.horizon + 1)
            lhs = self._lhs.translate(ctx, step)
            rhs = self._rhs.translate(ctx, step)
            lit = data.add_literal(ctx.backend)
            match self._operator:
                case "<>":
                    ctx.backend.rule([], [-lit, rhs, lhs])
                    ctx.backend.rule([], [-lit, -rhs, -lhs])
                    ctx.backend.rule([], [lit, rhs, -lhs])
                    ctx.backend.rule([], [lit, -rhs, lhs])
                case "&":
                    make_disjunction(ctx.backend, -lit, -lhs, -rhs)
                case "<-":
                    make_disjunction(ctx.backend, lit, lhs, -rhs)
                case "->":
                    make_disjunction(ctx.backend, lit, -lhs, rhs)
                case _:
                    make_disjunction(ctx.backend, lit, lhs, rhs)


# {{{1 temporal formulas


class Previous(BodyFormula):
    """
    A formula referring to a previous state.
    """

    def __init__(self, arg: BodyFormula, n: int, weak: bool) -> None:
        """
        Initialize the formula.

        Args:
            arg: The argument of the operator.
            n: The number of steps to look back.
            weak: Whether the operator is weak.
        """
        assert n > 0
        super().__init__(f"({n}{'<:' if weak else '<'}{arg._rep})")
        self._arg = arg
        self._weak = weak
        self._n = n

    def do_translate(self, ctx: Context, step: int, data: StepData) -> None:
        """
        Use the literal of the argument at the previous step.

        Before the initial state, the formula is true if the operator is weak
        and false otherwise.
        """
        if data.literal is None:
            assert step in range(ctx.horizon + 1)
            if step >= self._n:
                data.literal = self._arg.translate(ctx, step - self._n)
            else:
                data.literal = -ctx.false_literal if self._weak else ctx.false_literal


class Initially(BodyFormula):
    """
    A formula referring to the initial state.
    """

    def __init__(self, arg: BodyFormula) -> None:
        """
        Initialize the formula with its argument.
        """
        super().__init__(f"(<<{arg._rep})")
        self._arg = arg

    def do_translate(self, ctx: Context, step: int, data: StepData) -> None:  # noqa: ARG002
        """
        Use the literal of the argument at the initial state.
        """
        if data.literal is None:
            data.literal = self._arg.translate(ctx, 0)


class Next(BodyFormula):
    """
    A formula referring to a next state.
    """

    def __init__(self, arg: BodyFormula, n: int, weak: bool) -> None:
        """
        Initialize the formula.

        Args:
            arg: The argument of the operator.
            n: The number of steps to look ahead.
            weak: Whether the operator is weak.
        """
        assert n > 0
        super().__init__(f"({n}{'>:' if weak else '>'}{arg._rep})")
        self._arg = arg
        self._weak = weak
        self._n = n

    def do_translate(self, ctx: Context, step: int, data: StepData) -> None:
        """
        Use the literal of the argument at the next step.

        If the next step is beyond the horizon, an external literal is created,
        which is true if the operator is weak and false otherwise, and the
        translation is deferred until the horizon is large enough.

        Note that the correctness of this translation requires that next
        operators are not used in rule heads, which is forbidden by the theory
        definition.
        """
        if data.literal is None:
            assert step in range(ctx.horizon + 1)
            if step + self._n <= ctx.horizon:
                data.literal = self._arg.translate(ctx, step + self._n)
                data.done = True
            else:
                data.literal = ctx.backend.atom()
                ctx.backend.external(data.literal, ExternalType.True_ if self._weak else ExternalType.False_)
                ctx.add_todo(self, step)
                data.done = False
        elif not data.done:
            assert step in range(ctx.horizon + 1)
            if step + self._n <= ctx.horizon:
                arg = self._arg.translate(ctx, step + self._n)
                make_equal(ctx.backend, data.literal, arg)
                ctx.backend.external(data.literal, ExternalType.Free)
                data.done = True
            else:
                ctx.add_todo(self, step)


class TelFormula(BodyFormula):
    """
    A since, trigger, release, or until formula.

    The future and past versions are implemented in subclasses. If the
    left-hand side is missing, the formula is an eventually or always formula.
    """

    def __init__(self, op: str, lhs: BodyFormula | None, rhs: BodyFormula) -> None:
        """
        Initialize the formula with its operator and arguments.
        """
        super().__init__(f"({'' if lhs is None else lhs._rep}{op}{rhs._rep})")
        self._op = op
        self._lhs = lhs
        self._rhs = rhs

    def _translate(self, ctx: Context, step: int, data: StepData, pre: int) -> None:
        """
        Add the clauses of the inductive translation.

        The literal pre is the literal obtained from the inductive step. Since
        the operators come in dual pairs, the same clauses are added for both
        with the literals inverted in the trigger and release case.
        """
        lhs = None if self._lhs is None else self._lhs.translate(ctx, step)
        rhs = self._rhs.translate(ctx, step)
        lit = data.add_literal(ctx.backend)
        if self._op in ("<*", ">*"):
            lit, rhs, pre = -lit, -rhs, -pre
            if lhs is not None:
                lhs = -lhs
        ctx.backend.rule([], [-lit, rhs])
        ctx.backend.rule([], [-rhs, -pre, lit])
        if lhs is not None:
            ctx.backend.rule([], [-lit, lhs, pre])
            ctx.backend.rule([], [-rhs, -lhs, lit])
        else:
            ctx.backend.rule([], [-lit, pre])


class TelFormulaP(TelFormula):
    """
    A since or trigger formula.
    """

    def __init__(self, op: str, lhs: BodyFormula | None, rhs: BodyFormula) -> None:
        """
        Initialize the formula with its operator and arguments.
        """
        super().__init__(op, lhs, rhs)
        # the number of steps translated so far
        self._translated = 0

    def do_translate(self, ctx: Context, step: int, data: StepData) -> None:
        """
        Translate the formula inductively over the previous steps.

        Missing previous steps are translated first in ascending order to
        avoid deep recursion.
        """
        if data.literal is None:
            assert step in range(ctx.horizon + 1)
            for previous in range(self._translated, step):
                self.translate(ctx, previous)
            if step == 0:
                data.literal = self._rhs.translate(ctx, step)
            else:
                self._translate(ctx, step, data, self.translate(ctx, step - 1))
            self._translated = step + 1


class TelFormulaN(TelFormula):
    """
    A release or until formula.
    """

    def __init__(self, op: str, lhs: BodyFormula | None, rhs: BodyFormula) -> None:
        """
        Initialize the formula with its operator and arguments.
        """
        super().__init__(op, lhs, rhs)
        self._future: BodyFormula | None = None

    def set_future(self, future: BodyFormula) -> None:
        """
        Set the formula referring to this formula in the next step.
        """
        self._future = future

    def do_translate(self, ctx: Context, step: int, data: StepData) -> None:
        """
        Translate the formula inductively over the next steps.
        """
        if data.literal is None:
            assert step in range(ctx.horizon + 1)
            assert self._future is not None
            fut = self._future.translate(ctx, step)
            self._translate(ctx, step, data, fut)


# {{{1 dynamic formulas


class DelFormula(BodyFormula):
    """
    A diamond or box formula.

    Subclasses provide the connectives distinguishing the two.
    """

    _brackets: ClassVar[tuple[str, str]]
    _choice: ClassVar[str]
    _check: ClassVar[str]
    _weak: ClassVar[bool]

    def __init__(self, path: Path, rhs: BodyFormula) -> None:
        """
        Initialize the formula with its path and argument.
        """
        left, right = self._brackets
        super().__init__(f"({left}{path._rep}{right}{rhs._rep})")
        self._path = path
        self._rhs = rhs

    def do_translate(self, ctx: Context, step: int, data: StepData) -> None:
        """
        Use the literal of the formula unfolding the outermost path operator.
        """
        if data.literal is None:
            data.add_literal(ctx.backend)
            self.add_atom(self._unfold(ctx).translate(ctx, step), step)

    def _unfold(self, ctx: Context) -> BodyFormula:
        """
        Return an equivalent formula unfolding the outermost path operator.
        """
        add, make, rhs = ctx.add_formula, type(self), self._rhs
        match self._path:
            case ChoicePath(path_lhs, path_rhs):
                lhs = add(make(path_lhs, rhs))
                return add(BooleanFormula(self._choice, add(make(path_rhs, rhs)), lhs))
            case SequencePath(path_lhs, path_rhs):
                return add(make(path_lhs, add(make(path_rhs, rhs))))
            case CheckPath(arg):
                return add(BooleanFormula(self._check, arg, rhs))
            case KleeneStarPath(arg):
                final = add(Negation(add(Next(add(BooleanConstant(True)), 1, False))))
                base = add(BooleanFormula("->", final, rhs))
                induct = add(BooleanFormula(self._choice, rhs, add(make(arg, self))))
                return add(BooleanFormula("&", base, induct))
            case SkipPath():
                return add(Next(rhs, 1, self._weak))


class DiamondFormula(DelFormula):
    """
    A formula holding if its argument holds after some run of its path.
    """

    _brackets = ("<", ">")
    _choice = "|"
    _check = "&"
    _weak = False


class BoxFormula(DelFormula):
    """
    A formula holding if its argument holds after all runs of its path.
    """

    _brackets = ("[", "]")
    _choice = "&"
    _check = "->"
    _weak = True


# {{{1 theory terms to formulas


def create_atom(lib: Library, rep: TheoryTerm, add_formula: AddFormula, positive: bool) -> BodyFormula:
    """
    Convert the given theory term into an atom with the given sign.

    Raises:
        RuntimeError: If the theory term does not represent an atom.
    """
    if rep.type == TheoryTermType.Symbol:
        return add_formula(Atom(rep.name, [], positive))
    if rep.type == TheoryTermType.Function:
        if rep.name == "-" and len(rep.arguments) == 1:
            return create_atom(lib, rep.arguments[0], add_formula, not positive)
        if rep.name not in g_all_operators:
            return add_formula(Atom(rep.name, [create_symbol(lib, arg) for arg in rep.arguments], positive))
    raise RuntimeError(f"invalid atom: {rep}")


def _is_atom(rep: TheoryTerm) -> bool:
    """
    Check whether the given theory term represents a positive atom.
    """
    return rep.type == TheoryTermType.Symbol or (
        rep.type == TheoryTermType.Function and rep.name not in g_all_operators
    )


def _keyword(rep: TheoryTerm, error: str) -> str:
    """
    Return the keyword of a theory term of form `&keyword`.
    """
    arg = rep.arguments[0]
    if arg.type != TheoryTermType.Symbol:
        raise RuntimeError(f"{error}: {rep}")
    return arg.name


def _create_check(lib: Library, rep: TheoryTerm, add_formula: AddFormula) -> BodyFormula:
    """
    Convert the argument of a check path into a formula.
    """
    if _is_atom(rep):
        return create_atom(lib, rep, add_formula, True)
    if rep.type == TheoryTermType.Function and rep.name == "&":
        keyword = _keyword(rep, "invalid dynamic formula")
        if keyword in ("true", "false"):
            return add_formula(BooleanConstant(keyword == "true"))
        raise RuntimeError(f"unknown identifier: {rep}")
    raise RuntimeError(f"invalid dynamic formula: {rep}")


def create_path(lib: Library, rep: TheoryTerm, add_formula: AddFormula) -> Path:
    """
    Convert the given theory term into a path.

    Raises:
        RuntimeError: If the theory term does not represent a path.
    """
    if _is_atom(rep):
        check = add_formula(CheckPath(create_atom(lib, rep, add_formula, True)))
        return add_formula(SequencePath(check, add_formula(SkipPath())))
    if rep.type == TheoryTermType.Function:
        args = rep.arguments
        if rep.name in g_path_binary_operators:
            lhs = create_path(lib, args[0], add_formula)
            rhs = create_path(lib, args[1], add_formula)
            return add_formula(ChoicePath(lhs, rhs) if rep.name == "+" else SequencePath(lhs, rhs))
        if rep.name == "?":
            return add_formula(CheckPath(_create_check(lib, args[0], add_formula)))
        if rep.name == "*":
            return add_formula(KleeneStarPath(create_path(lib, args[0], add_formula)))
        if rep.name == "&":
            keyword = _keyword(rep, "invalid dynamic formula")
            if keyword == "true":
                return add_formula(SkipPath())
            if keyword == "false":
                return add_formula(CheckPath(add_formula(BooleanConstant(False))))
            raise RuntimeError(f"unknown identifier: {rep}")
    raise RuntimeError(f"invalid dynamic formula: {rep}")


def create_dynamic_formula(lib: Library, rep: TheoryTerm, add_formula: AddFormula) -> BodyFormula:
    """
    Convert the given theory term into a dynamic formula.

    Raises:
        RuntimeError: If the theory term does not represent a dynamic formula.
    """
    if _is_atom(rep):
        return create_atom(lib, rep, add_formula, True)
    if rep.type == TheoryTermType.Function:
        args = rep.arguments
        if rep.name in g_del_operators:
            path = create_path(lib, args[0], add_formula)
            rhs = create_dynamic_formula(lib, args[1], add_formula)
            return add_formula(BoxFormula(path, rhs) if rep.name == ".>*" else DiamondFormula(path, rhs))
        if rep.name == "&":
            keyword = _keyword(rep, "invalid dynamic formula")
            if keyword in ("true", "false"):
                return add_formula(BooleanConstant(keyword == "true"))
            if keyword == "final":
                return add_formula(BoxFormula(add_formula(SkipPath()), add_formula(BooleanConstant(False))))
            raise RuntimeError(f"unknown identifier: {rep}")
    raise RuntimeError(f"invalid dynamic formula: {rep}")


def _create_temporal(lib: Library, rep: TheoryTerm, add_formula: AddFormula) -> BodyFormula:
    """
    Convert a theory term whose name is a temporal operator into a formula.
    """
    args = rep.arguments
    rhs = create_formula(lib, args[-1], add_formula)
    match rep.name:
        case "<" | "<:":
            n = 1 if len(args) == 1 else create_shift(args[0])
            return rhs if n == 0 else add_formula(Previous(rhs, n, rep.name == "<:"))
        case ">" | ">:":
            n = 1 if len(args) == 1 else create_shift(args[0])
            return rhs if n == 0 else add_formula(Next(rhs, n, rep.name == ">:"))
        case "<<":
            return add_formula(Initially(rhs))
    lhs = None if len(args) == 1 else create_formula(lib, args[0], add_formula)
    match rep.name:
        case "<;" | "<:;":
            assert lhs is not None
            return add_formula(BooleanFormula("&", add_formula(Previous(lhs, 1, rep.name == "<:;")), rhs))
        case ";>" | ";>:":
            assert lhs is not None
            return add_formula(BooleanFormula("&", lhs, add_formula(Next(rhs, 1, rep.name == ";>:"))))
        case "<*" | "<?":
            return add_formula(TelFormulaP(rep.name, lhs, rhs))
        case ">*" | ">?":
            formula = add_formula(TelFormulaN(rep.name, lhs, rhs))
            formula.set_future(add_formula(Next(formula, 1, rep.name == ">*")))
            return formula
    assert rep.name == ">>"
    final = add_formula(Negation(add_formula(Atom("__final", [], True))))
    formula = add_formula(TelFormulaN(">*", None, add_formula(BooleanFormula("|", final, rhs))))
    formula.set_future(add_formula(Next(formula, 1, True)))
    return formula


def create_formula(lib: Library, rep: TheoryTerm, add_formula: AddFormula) -> BodyFormula:
    """
    Convert the given theory term into a temporal formula.

    Raises:
        RuntimeError: If the theory term does not represent a temporal formula.
    """
    if rep.type == TheoryTermType.Symbol:
        return create_atom(lib, rep, add_formula, True)
    if rep.type != TheoryTermType.Function:
        raise RuntimeError(f"invalid temporal formula: {rep}")
    args = rep.arguments
    if rep.name in g_binary_operators and len(args) == 2:
        lhs = create_formula(lib, args[0], add_formula)
        rhs = create_formula(lib, args[1], add_formula)
        return add_formula(BooleanFormula(rep.name, lhs, rhs))
    if rep.name in g_unary_operators and len(args) == 1:
        return add_formula(Negation(create_formula(lib, args[0], add_formula)))
    if rep.name in g_tel_operators:
        return _create_temporal(lib, rep, add_formula)
    if rep.name == "&":
        keyword = _keyword(rep, "invalid temporal formula")
        if keyword in ("initial", "final"):
            return add_formula(Atom(f"__{keyword}", [], True))
        if keyword in ("true", "false"):
            return add_formula(BooleanConstant(keyword == "true"))
        raise RuntimeError(f"unknown identifier: {rep}")
    return create_atom(lib, rep, add_formula, True)


def translate_conjunction(formulas: Sequence[BodyFormula], add_formula: AddFormula) -> BodyFormula:
    """
    Return a formula corresponding to the conjunction of the given formulas.
    """
    if not formulas:
        return BooleanConstant(True)
    first, *rest = sorted(formulas, key=lambda x: x._rep)
    return reduce(lambda lhs, rhs: add_formula(BooleanFormula("&", lhs, rhs)), rest, first)


def translate_elements(
    lib: Library, elements: Sequence[TheoryElement], add_formula: AddFormula, dynamic: bool
) -> BodyFormula:
    """
    Translate the given theory elements into a conjunction.

    This corresponds to the handling of conditional literals in clingo except
    that only the classical case is supported.

    Args:
        lib: The library to store symbols in.
        elements: The theory elements to translate.
        add_formula: Callback to add formulas.
        dynamic: Whether the elements are dynamic or temporal formulas.

    Returns:
        The resulting formula.
    """
    create = create_dynamic_formula if dynamic else create_formula
    formulas = []
    for element in elements:
        formula = create(lib, element.tuple[0], add_formula)
        if element.condition:
            literals = [add_formula(NumericLiteral(literal)) for literal in element.condition]
            condition = translate_conjunction(literals, add_formula)
            formula = add_formula(BooleanFormula("->", condition, formula))
        formulas.append(formula)
    return translate_conjunction(formulas, add_formula)
