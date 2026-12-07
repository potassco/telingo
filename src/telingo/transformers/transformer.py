"""
Basic infrastructure to traverse and rewrite clingo ASTs.

Also provides constants and helpers used during translation.
"""

from collections.abc import Sequence
from functools import singledispatchmethod
from typing import Any

from clingo.ast.body import BodyLiteral
from clingo.ast.head import HeadDisjunction, HeadSimpleLiteral
from clingo.ast.literals import LiteralBoolean, LiteralSymbolic, Sign
from clingo.ast.statements import Statement, StatementExternal, StatementRule
from clingo.ast.terms import Term, TermSymbolic
from clingo.core import Library, Location, Position
from clingo.symbol import Function

__all__ = [
    "Transformer",
    "external",
    "g_future_prefix",
    "g_time_parameter_name",
    "g_time_parameter_name_alt",
    "g_variable_prefix",
    "is_constraint",
    "is_disjunction",
    "is_normal",
    "make_location",
    "str_location",
    "time_term",
]

g_future_prefix = "__future_"
"""Prefix for predicates referring to the future."""
g_variable_prefix = "X"
"""Prefix for auxiliary variables."""
g_time_parameter_name = "__t"
"""Name of the time parameter."""
g_time_parameter_name_alt = "__u"
"""Name of the second time parameter used when grounding rules within a range."""


def str_location(loc: Location) -> str:
    """
    Turn a location into a readable string.
    """
    begin, end = loc.begin, loc.end
    ret = f"{begin.file}:{begin.line}:{begin.column}"
    if begin.file != end.file:
        return f"{ret}-{end.file}:{end.line}:{end.column}"
    if begin.line != end.line:
        return f"{ret}-{end.line}:{end.column}"
    if begin.column != end.column:
        return f"{ret}-{end.column}"
    return ret


def make_location(lib: Library, name: str = "<transform>") -> Location:
    """
    Create a location for generated AST nodes.
    """
    pos = Position(lib, name, 1, 1)
    return Location(pos, pos)


def time_term(lib: Library, loc: Location, name: str = g_time_parameter_name) -> TermSymbolic:
    """
    Create the term referring to the given time parameter.
    """
    return TermSymbolic(lib, loc, Function(lib, name))


def is_constraint(stm: Statement) -> bool:
    """
    Check if the given statement is a constraint.

    As a special case this function also considers rules with a negative
    literal in the head as a constraint.
    """
    if not isinstance(stm, StatementRule) or not isinstance(stm.head, HeadSimpleLiteral):
        return False
    lit = stm.head.literal
    return (isinstance(lit, LiteralBoolean) and not lit.value) or lit.sign != Sign.NoSign


def is_normal(stm: Statement) -> bool:
    """
    Check if the given statement is a normal rule.
    """
    return (
        isinstance(stm, StatementRule)
        and isinstance(stm.head, HeadSimpleLiteral)
        and isinstance(stm.head.literal, LiteralSymbolic)
        and stm.head.literal.sign == Sign.NoSign
    )


def is_disjunction(stm: Statement) -> bool:
    """
    Check if the given statement is a disjunctive rule.

    Normal rules and constraints are not considered disjunctions.
    """
    return isinstance(stm, StatementRule) and isinstance(stm.head, HeadDisjunction)


def external(lib: Library, loc: Location, atom: Term, body: Sequence[BodyLiteral]) -> StatementExternal:
    """
    Create an external directive that is false by default.
    """
    return StatementExternal(lib, loc, atom, body, TermSymbolic(lib, loc, Function(lib, "false")))


class Transformer:
    """
    Base class for AST transformers built on `functools.singledispatchmethod`.

    Subclasses define their own dispatching `visit` method whose generic case
    calls `fallback`, which transforms the children of a node. Following the
    protocol of `clingo.ast.AST.transform`, handlers return a new node or
    `None` if the node did not change. Calling a transformer always returns the
    resulting node.
    """

    def __init__(self, lib: Library) -> None:
        """
        Create a transformer storing nodes in the given library.
        """
        self.lib = lib

    def fallback(self, node: Any, *args: Any, **kwargs: Any) -> Any:
        """
        Transform the children of the given node.
        """
        return node.transform(self.lib, self.visit, *args, **kwargs)

    @singledispatchmethod
    def visit(self, node: Any, *args: Any, **kwargs: Any) -> Any:
        """
        Visit the given node.
        """
        return self.fallback(node, *args, **kwargs)

    def __call__(self, node: Any, *args: Any, **kwargs: Any) -> Any:
        """
        Transform the given node returning the (possibly unchanged) node.
        """
        ret = self.visit(node, *args, **kwargs)
        return node if ret is None else ret
