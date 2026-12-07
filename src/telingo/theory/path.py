"""
Path expressions of dynamic formulas.
"""

from dataclasses import dataclass
from functools import cached_property
from typing import TYPE_CHECKING, TypeAlias

if TYPE_CHECKING:
    from .body import BodyFormula

__all__ = ["CheckPath", "ChoicePath", "KleeneStarPath", "Path", "SequencePath", "SkipPath"]


@dataclass(frozen=True)
class SkipPath:
    """
    The path advancing one step.
    """

    @cached_property
    def _rep(self) -> str:
        """
        The unique representation of the path.
        """
        return "(&skip)"


@dataclass(frozen=True)
class CheckPath:
    """
    The path checking that a formula holds without advancing.
    """

    arg: "BodyFormula"

    @cached_property
    def _rep(self) -> str:
        """
        The unique representation of the path.
        """
        return f"({self.arg._rep}?)"


@dataclass(frozen=True)
class ChoicePath:
    """
    The path following either one of two paths.
    """

    lhs: "Path"
    rhs: "Path"

    @cached_property
    def _rep(self) -> str:
        """
        The unique representation of the path.
        """
        return f"({self.lhs._rep}+{self.rhs._rep})"


@dataclass(frozen=True)
class SequencePath:
    """
    The path following one path after the other.
    """

    lhs: "Path"
    rhs: "Path"

    @cached_property
    def _rep(self) -> str:
        """
        The unique representation of the path.
        """
        return f"({self.lhs._rep};;{self.rhs._rep})"


@dataclass(frozen=True)
class KleeneStarPath:
    """
    The path following a path an arbitrary number of times.
    """

    arg: "Path"

    @cached_property
    def _rep(self) -> str:
        """
        The unique representation of the path.
        """
        return f"({self.arg._rep}*)"


Path: TypeAlias = SkipPath | CheckPath | ChoicePath | SequencePath | KleeneStarPath
"""A path expression."""
