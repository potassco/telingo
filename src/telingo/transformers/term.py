"""
Transformation of atoms (represented as terms) adding time parameters.
"""

from functools import singledispatchmethod
from typing import Any, TypeAlias

from clingo.ast.terms import (
    ArgumentTuple,
    BinaryOperator,
    Term,
    TermBinaryOperation,
    TermFunction,
    TermSymbolic,
    TermUnaryOperation,
    UnaryOperator,
)
from clingo.core import Library, Location
from clingo.symbol import Number, SymbolType

from .transformer import Transformer, g_future_prefix, str_location, time_term

__all__ = ["FuturePredicate", "TermTransformer"]

FuturePredicate: TypeAlias = tuple[str, int, bool, int]
"""
A predicate referring to the future given by its name, arity, sign, and the
number of next operators.
"""


class TermTransformer(Transformer):
    """
    Adds time parameters to atoms.

    Traverses the term representing an atom until a function is found. It then
    adds a time parameter to its arguments, optionally rewriting and recording
    the predicate name.

    The visit methods take the following additional arguments:

    - `replace_future`: Whether atoms referring to the future have to be
      replaced by a special future atom.
    - `fail_future`: Fail if the atom refers to the future.
    - `fail_past`: Fail if the atom refers to the past.

    Attributes:
        future_predicates: The set of predicates referring to the future.
        max_shift: The maximum number of steps the transformed atoms look into
            the future (if they are not replaced by future atoms).
    """

    def __init__(self, lib: Library, future_predicates: set[FuturePredicate]) -> None:
        """
        Create a transformer recording future predicates in the given set.
        """
        super().__init__(lib)
        self.future_predicates = future_predicates
        self.max_shift = 0
        self._positive = True

    def _get_param(
        self,
        name: str,
        arity: int,
        location: Location,
        replace_future: bool,
        fail_future: bool,
        fail_past: bool,
    ) -> tuple[str, list[Term]]:
        """
        Strip previous and next operators from function names.

        Returns the updated name plus the time arguments to append.
        Furthermore, if the initially operator (_ prefix) is used, then the
        time parameter is replaced with 0.

        If replace_future is set this also introduces a new name for the
        predicate, which is recorded in the set of future predicates. In this
        case the name is prefixed with `__future_`.

        Example for body atoms:

            p(X) :- 'q(X)

        becomes

            p(X,t) :- q(X,t-1)

        Example for head atoms (replace_future=True):

            p''(X) :- q(X).

        becomes

            __future_p(X,2,t) :- q(X,t).

        and the future predicates are extended with (p,1,True,2).
        """
        lib = self.lib
        n = name.strip("'")
        leading = len(name) - len(name.lstrip("'"))
        shift = len(name) - len(n) - 2 * leading

        initially = False
        if n.startswith("_") and not n.startswith("__"):
            n = n[1:]
            if n.startswith("'") or name.startswith("'") or name.endswith("'"):
                raise RuntimeError(f"initially operator cannot be used with primes: {str_location(location)}")
            initially = True

        if n.endswith("_") and not n.endswith("__"):
            n = n[:-1]
            if n.endswith("'") or name.startswith("'") or name.endswith("'"):
                raise RuntimeError(f"finally operator cannot be used with primes: {str_location(location)}")
            if initially:
                raise RuntimeError(f"finally and initially operator cannot be used together: {str_location(location)}")
            raise RuntimeError(f"finally operator not yet supported: {str_location(location)}")

        params: list[Term] = [time_term(lib, location)]
        if fail_future and shift > 0:
            raise RuntimeError(f"future atoms not supported in this context: {str_location(location)}")
        if fail_past and (shift < 0 or initially):
            raise RuntimeError(f"past atoms not supported in this context: {str_location(location)}")
        if shift > 0:
            if replace_future:
                self.future_predicates.add((n, arity, self._positive, shift))
                n = g_future_prefix + n
                params.insert(0, TermSymbolic(lib, location, Number(lib, shift)))
            else:
                self.max_shift = max(self.max_shift, shift)
        if shift != 0:
            params[-1] = TermBinaryOperation(
                lib, location, params[-1], BinaryOperator.Plus, TermSymbolic(lib, location, Number(lib, shift))
            )
        elif initially:
            params[-1] = TermSymbolic(lib, location, Number(lib, 0))
        return n, params

    @singledispatchmethod
    def visit(self, node: Any, *_args: Any) -> Any:
        """
        Add a time parameter to the atom represented by the given term.

        Terms other than functions and their classical negation do not
        represent atoms.
        """
        raise RuntimeError(f"invalid atom: {str_location(node.location)}")

    @visit.register
    def _(self, term: TermUnaryOperation, *args: Any) -> Term:
        """
        Track classical negation.
        """
        if term.operator_type != UnaryOperator.Minus:
            raise RuntimeError(f"invalid atom: {str_location(term.location)}")
        self._positive = not self._positive
        try:
            return self.fallback(term, *args)
        finally:
            self._positive = not self._positive

    @visit.register
    def _(self, term: TermFunction, *args: Any) -> Term:
        """
        Add the time parameter to all argument tuples of the function.

        See `_get_param` for more information.
        """
        name = term.name
        pool = []
        for tup in term.pool or [ArgumentTuple(self.lib)]:
            name, params = self._get_param(term.name, len(tup.arguments), term.location, *args)
            pool.append(tup.update(self.lib, arguments=[*tup.arguments, *params]))
        return term.update(self.lib, name=name, pool=pool)

    @visit.register
    def _(self, term: TermSymbolic, *args: Any) -> Term:
        """
        Convert symbolic atoms into functions before adding the time parameter.
        """
        lib, sym, loc = self.lib, term.symbol, term.location
        if sym.type != SymbolType.Function:
            raise RuntimeError(f"invalid atom: {str_location(loc)}")
        pool = [ArgumentTuple(lib, [TermSymbolic(lib, loc, arg) for arg in sym.arguments])]
        ret: Term = TermFunction(lib, loc, sym.name, pool)
        if sym.is_negative:
            ret = TermUnaryOperation(lib, loc, UnaryOperator.Minus, ret)
        return self(ret, *args)
