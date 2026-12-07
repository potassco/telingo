"""
Basic functions and classes for the translation of temporal formulas.
"""

from abc import ABC, abstractmethod
from collections.abc import Callable, Hashable
from dataclasses import dataclass
from typing import Final, Protocol, TypeVar

from clingo.backend import Backend
from clingo.base import Base, TheoryTerm, TheoryTermType
from clingo.core import Library
from clingo.symbol import Function, Infimum, Number, String, Supremum, Symbol, SymbolType, Tuple_

__all__ = [
    "AddFormula",
    "Context",
    "Formula",
    "Representable",
    "RepresentableT",
    "create_number",
    "create_shift",
    "create_symbol",
    "g_all_operators",
    "g_arithmetic_operators",
    "g_binary_operators",
    "g_del_operators",
    "g_path_binary_operators",
    "g_path_unary_operators",
    "g_tel_operators",
    "g_unary_operators",
    "make_disjunction",
    "make_equal",
]


class Representable(Protocol):
    """
    An object with a unique representation.
    """

    @property
    def _rep(self) -> Hashable:
        """
        The unique representation of the object.
        """
        ...


RepresentableT = TypeVar("RepresentableT", bound=Representable)
"""Type variable for objects with a unique representation."""


class AddFormula(Protocol):
    """
    Callback adding a formula to a theory.

    The callback returns an equivalent formula that has been added before or
    the given formula if there is none.
    """

    def __call__(self, formula: RepresentableT, /) -> RepresentableT:
        """
        Add the given formula.
        """
        ...


def make_equal(backend: Backend, a: int, b: int) -> None:
    """
    Add clauses for `a <-> b`.
    """
    backend.rule([], [a, -b])
    backend.rule([], [-a, b])


def make_disjunction(backend: Backend, e: int, a: int, b: int) -> None:
    """
    Add clauses for `e <-> a | b`.
    """
    backend.rule([], [e, -a, -b])
    backend.rule([], [-e, a])
    backend.rule([], [-e, b])


class Formula(ABC):
    """
    Base class of all temporal and Boolean formulas.
    """

    @property
    @abstractmethod
    def _rep(self) -> Hashable:
        """
        The unique representation of the formula.
        """

    @abstractmethod
    def translate(self, ctx: "Context", step: int) -> int | None:
        """
        Translate the formula at the given step.
        """


@dataclass
class Context:
    """
    Arguments used throughout the translation of formulas.

    Attributes:
        lib: The library to store symbols in.
        backend: The backend to add rules to.
        symbols: The symbolic atoms of the ground program.
        add_todo: Callback to add formulas that have to be translated later.
        add_formula: Callback to add formulas to the theory.
        make_false_literal: Callback to obtain a false literal.
        horizon: The current horizon.
    """

    lib: Library
    backend: Backend
    symbols: Base
    add_todo: Callable[[Formula, int], None]
    add_formula: AddFormula
    make_false_literal: Callable[[Backend], int]
    horizon: int

    @property
    def false_literal(self) -> int:
        """
        A literal that is always false.
        """
        return self.make_false_literal(self.backend)


g_binary_operators: Final = frozenset({"&", "|", "<>", "<-", "->"})
"""Binary Boolean connectives."""

g_unary_operators: Final = frozenset({"~"})
"""Unary Boolean connectives."""

g_arithmetic_operators: Final = frozenset({"+", "-"})
"""Binary arithmetic operators."""

g_tel_operators: Final = frozenset({"<", ">", "<:", ">:", "<*", ">*", ">?", "<?", ">>", "<<", "<;", "<:;", ";>", ";>:"})
"""Temporal connectives."""

g_del_operators: Final = frozenset({".>*", ".>?"})
"""Dynamic connectives."""

g_path_unary_operators: Final = frozenset({"*", "?"})
"""Unary path operators."""

g_path_binary_operators: Final = frozenset({";;", "+"})
"""Binary path operators."""

g_all_operators: Final = (
    g_binary_operators
    | g_unary_operators
    | g_arithmetic_operators
    | g_tel_operators
    | g_del_operators
    | g_path_unary_operators
    | g_path_binary_operators
)
"""All temporal, dynamic, and path operators."""


def create_number(rep: TheoryTerm) -> int:
    """
    Evaluate the given theory term to a number.
    """
    if rep.type == TheoryTermType.Function:
        args = rep.arguments
        if rep.name == "-" and len(args) == 1:
            return -create_number(args[0])
        if rep.name in g_arithmetic_operators and len(args) == 2:
            lhs = create_number(args[0])
            rhs = create_number(args[1])
            return lhs + rhs if rep.name == "+" else lhs - rhs
    elif rep.type == TheoryTermType.Number and rep.number >= 0:
        return rep.number
    # TODO: this case should be handled as in AG
    #       the corresponding formula should evaluate to false
    raise RuntimeError(f"number expected: {rep}")


def create_shift(rep: TheoryTerm) -> int:
    """
    Evaluate the given theory term to the number of steps of an operator.

    Raises:
        RuntimeError: If the number of steps is negative.
    """
    ret = create_number(rep)
    if ret < 0:
        raise RuntimeError(f"non-negative number expected: {rep}")
    return ret


def create_symbol(lib: Library, rep: TheoryTerm) -> Symbol:
    """
    Convert the given theory term into a symbol.

    Args:
        lib: The library to store symbols in.
        rep: The theory term to convert.

    Returns:
        The resulting symbol.

    Raises:
        RuntimeError: If the theory term does not represent a symbol.
    """
    if rep.type == TheoryTermType.Number:
        return Number(lib, rep.number)
    if rep.type in (TheoryTermType.List, TheoryTermType.Set):
        raise RuntimeError(f"invalid symbol: {rep}")
    if rep.type == TheoryTermType.Function and rep.name in g_arithmetic_operators:
        if len(rep.arguments) == 1:
            rhs = create_symbol(lib, rep.arguments[0])
            if rep.name == "-":
                if rhs.type == SymbolType.Number:
                    return Number(lib, -rhs.number)
                if rhs.type == SymbolType.Function:
                    return Function(lib, rhs.name, rhs.arguments, not rhs.is_positive)
        elif len(rep.arguments) == 2:
            return Number(lib, create_number(rep))
        raise RuntimeError(f"invalid symbol: {rep}")
    if rep.type == TheoryTermType.Tuple:
        return Tuple_(lib, [create_symbol(lib, arg) for arg in rep.arguments])
    name = rep.name
    if name in g_binary_operators or name in g_unary_operators or name in g_tel_operators:
        raise RuntimeError(f"invalid symbol: {rep}")
    args = [] if rep.type == TheoryTermType.Symbol else rep.arguments
    if not args:
        if name == "#inf":
            return Infimum
        if name == "#sup":
            return Supremum
        if len(name) > 1 and name.startswith('"') and name.endswith('"'):
            return String(lib, name[1:-1])
    return Function(lib, name, [create_symbol(lib, arg) for arg in args])
