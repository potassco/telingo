"""
Translation of (ground) temporal theory atoms into rules via clingo's backend.
"""

from collections.abc import Hashable
from typing import cast

from clingo.backend import Backend
from clingo.control import Control
from clingo.core import Library

from .body import translate_elements
from .formula import Context, Formula, Representable, RepresentableT
from .head import translate_formula

__all__ = ["Theory"]


class Theory:
    """
    A set of formulas translated incrementally into rules.
    """

    def __init__(self, lib: Library) -> None:
        """
        Initialize an empty theory storing symbols in the given library.
        """
        self._lib = lib
        # map from types and unique representations to formulas
        self._formulas: dict[tuple[type, Hashable], Representable] = {}
        # keys of the formulas in the todo list (to avoid duplicates)
        self._todo_keys: set[tuple[int, type, Hashable]] = set()
        # formulas to translate with their steps
        self._todo: list[tuple[int, Formula]] = []
        self._false_literal: int | None = None

    def add_formula(self, formula: RepresentableT) -> RepresentableT:
        """
        Add the given formula.

        Returns:
            An equivalent formula added before or the formula itself.
        """
        return cast(RepresentableT, self._formulas.setdefault((type(formula), formula._rep), formula))

    def add_todo(self, formula: Formula, step: int) -> None:
        """
        Add the given formula to be translated at the given step.
        """
        key = (step, type(formula), formula._rep)
        if key not in self._todo_keys:
            self._todo_keys.add(key)
            self._todo.append((step, formula))

    def false_literal(self, backend: Backend) -> int:
        """
        Return a literal that is always false.

        The literal is added to the given backend on first use.
        """
        if self._false_literal is None:
            self._false_literal = backend.atom()
        return self._false_literal

    def translate(self, horizon: int, prg: Control) -> None:
        """
        Translate the theory atoms of the given control object.

        All pending formulas are translated for the given horizon.
        """
        lib = self._lib
        for atom in prg.base.theory:
            name = atom.name
            if len(name.arguments) != 1:
                continue
            step = name.arguments[0].number
            match name.name:
                case "del" | "tel":
                    formula = translate_elements(lib, atom.elements, self.add_formula, name.name == "del")
                    formula.add_atom(atom.literal, step)
                    self.add_todo(formula, step)
                case "__tel_head":
                    self.add_todo(translate_formula(lib, atom, self.add_formula), step)

        if self._todo:
            todo, self._todo, self._todo_keys = self._todo, [], set()
            with prg.backend as backend:
                ctx = Context(lib, backend, prg.base, self.add_todo, self.add_formula, self.false_literal, horizon)
                for step, formula in todo:
                    formula.translate(ctx, step)
