"""
This module exports functions to translate (ground) theory atoms to rules via
clingo's backend.
"""

from clingo.control import Control
from clingo.core import Library

from .body import translate_elements
from .formula import Context
from .head import translate_formula

__all__ = ["Theory"]


class Theory:
    """
    Class holding a set of formulas.

    Formulas can be added to this theory incrementally. Such formulas are then
    also incrementally translated into rules.

    Members:
    __formulas      -- A dictionary of formulas mapping string representations
                       to actual formulas.
    __todo_keys     -- Set of keys of formulas that still have to be translated
                       (makes sure that formulas in the todo list appear only
                       once).
    __todo          -- List of formulas to translate.
    __false_literal -- A literal that is false used during translation.
    """

    def __init__(self, lib: Library):
        """
        Initializes an empty theory.
        """
        self.__lib = lib
        self.__formulas = {}
        self.__todo_keys = set()
        self.__todo = []
        self.__false_literal = None

    def add_formula(self, formula):
        """
        Add the given formula to the theory.
        """
        formula = self.__formulas.setdefault(formula._rep, formula)
        return formula

    def add_todo(self, formula, step):
        """
        Add the given formula to the todo list.

        Arguments:
        formula -- The formula to add.
        step    -- The step at which to translate the formula.
        """
        key = (step, formula._rep)
        if key not in self.__todo_keys:
            self.__todo_keys.add(key)
            self.__todo.append((step, formula))

    def false_literal(self, backend):
        """
        Returns a false program literal.

        Arguments:
        backend -- The backend to add the literal to if there is no false
                   literal yet.
        """
        if self.__false_literal is None:
            self.__false_literal = backend.atom()
        return self.__false_literal

    def translate(self, horizon: int, prg: Control) -> None:
        """
        Translates the next step for the given horizon.

        Also adds theory atoms from prg.

        Arguments:
        horizon -- The current horizon.
        prg     -- Control object (with theory atoms).
        """
        lib = self.__lib
        for atom in prg.base.theory:
            name = atom.name
            if len(name.arguments) != 1:
                continue
            step = name.arguments[0].number
            if name.name == "del":
                formula = translate_elements(lib, atom.elements, self.add_formula, True)
                formula.add_atom(atom.literal, step)
                self.add_todo(formula, step)
            elif name.name == "tel":
                formula = translate_elements(lib, atom.elements, self.add_formula, False)
                formula.add_atom(atom.literal, step)
                self.add_todo(formula, step)
            elif name.name == "__tel_head":
                formula = translate_formula(lib, atom, self.add_formula)
                self.add_todo(formula, step)

        if self.__todo:
            todo, self.__todo, self.__todo_keys = self.__todo, [], set()
            with prg.backend as b:
                ctx = Context(lib, b, prg.base, self.add_todo, self.add_formula, self.false_literal, horizon)
                for step, formula in todo:
                    formula.translate(ctx, step)
