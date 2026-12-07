"""
The telingo module contains functions to translate and solve temporal logic
programs.

Classes:
TelApp -- Main application class.

Functions:
imain -- Function to run the incremental solving loop.
main  -- Main function starting an extended clingo application.
"""

import sys
from collections.abc import Callable, Sequence
from textwrap import dedent

from clingo.app import App, AppOptions, clingo_main
from clingo.ast import Program
from clingo.backend import ExternalType
from clingo.control import Control
from clingo.core import Library
from clingo.solve import Model
from clingo.symbol import Function, Number

from .theory import Theory
from .transformers import transform

__all__ = ["TelApp", "imain", "main", "transform"]

__version__ = "3.0.0"


def _set_external(lib: Library, prg: Control, name: str, step: int, value: ExternalType) -> None:
    """
    Set the truth value of the external atom `name(step)`.
    """
    atom = prg.base.get(Function(lib, name, [Number(lib, step)]))
    if atom is not None:
        with prg.backend as backend:
            backend.external(atom.literal, value)


def imain(lib: Library, prg: Control, future_sigs, program_parts, on_model: Callable[[Model, int], object] | None = None,
          imin: int = 0, imax: int | None = None, istop: str = "SAT") -> None:
    """
    Take a program object and runs the incremental main solving loop.

    For each pair (name, arity) in future_sigs all atoms in the program base
    with the time parameter referring to the future are set to false. For
    example, given (p, 2) and atoms  p(x,1) in step 0, the atom would p(x,1)
    would be set to false via an assumption. In the following time steps, it
    would not be set to False.

    The list program_parts contains all program parts appearing in the program
    in form of triples (root, name, range) where root is either "initial" (time
    step 0), "always" (time steps >= 0), or "dynamic" (time steps > 0) and
    range is a list of integers for which the part has to be grounded
    backwards. Given range [0, 1] and root "always", at each iteration the
    program part would be grounded at horizon and horizon-1. The latter only if
    the horizon is greater than 0.

    Arguments:
    lib           -- Library storing symbols.
    prg           -- Control object holding the program.
    future_sigs   -- Signatures of predicates whose future incarnations have to
                     be set to False.
    program_parts -- Program parts to ground.
    on_model      -- Optional callback receiving models and the current horizon.
    imin          -- Minimum number of iterations.
    imax          -- Maximum number of iterations.
    istop         -- When to stop.
    """
    thy = Theory(lib)
    step, ret = 0, None
    while ((imax is None or step < imax) and
           (step == 0 or step < imin or (
               (istop == "SAT" and not ret.satisfiable) or
               (istop == "UNSAT" and not ret.unsatisfiable) or
               (istop == "UNKNOWN" and not ret.unknown)))):
        parts = []
        for root_name, part_name, rng in program_parts:
            for i in rng:
                if ((step - i >= 0 and root_name == "always") or
                        (step - i > 0 and root_name == "dynamic") or
                        (step - i == 0 and root_name == "initial")):
                    parts.append((part_name, [Number(lib, step - i), Number(lib, step)]))
        if step > 0:
            _set_external(lib, prg, "__final", step - 1, ExternalType.Release)
        prg.ground(parts)
        thy.translate(step, prg)
        _set_external(lib, prg, "__final", step, ExternalType.True_)
        assumptions = []
        for name, arity, positive in future_sigs:
            atoms = prg.base.get((name, arity, positive))
            if atoms is None:
                continue
            for sym, atom in atoms.items():
                if sym.arguments[-1].number > step:
                    assumptions.append(-atom.literal)
        horizon = step
        callback = None if on_model is None else lambda m: on_model(m, horizon)
        ret = prg.solve(on_model=callback, assumptions=assumptions)
        step += 1


class TelApp(App):
    """
    Application object as accepted by `clingo.app.clingo_main`.

    Rewrites the incoming temporal logic programs into incremental ASP programs
    and solves them.
    """

    def __init__(self, lib: Library):
        """
        Initializes the application setting the program name.
        """
        super().__init__("telingo", __version__)
        self._lib = lib
        self._imin = 0
        self._imax = None
        self._istop = "SAT"

    def _parse_imin(self, value: str) -> None:
        self._imin = int(value)
        if self._imin < 0:
            raise ValueError("tmin must be non-negative")

    def _parse_imax(self, value: str) -> None:
        if value:
            self._imax = int(value)
            if self._imax < 0:
                raise ValueError("tmax must be non-negative")
        else:
            self._imax = None

    def _parse_istop(self, value: str) -> None:
        self._istop = value.upper()
        if self._istop not in ("SAT", "UNSAT", "UNKNOWN"):
            raise ValueError("tstop must be one of sat, unsat, or unknown")

    def register_options(self, options: AppOptions) -> None:
        # let clasp print the atoms of a model grouped by state
        options.set_default_value("out-step", "last:State")
        options.set_default_value("out-pred-sep", "\n")
        group = "Telingo Options"
        options.add(group, "tmin", "Minimum number of solving steps [0]", self._parse_imin, argument="<n>")
        options.add(group, "tmax", "Maximum number of solving steps []", self._parse_imax, argument="<n>")
        options.add(group, "tstop", dedent("""\
            Stop criterion [sat]
                  <arg>: {sat|unsat|unknown}"""), self._parse_istop)

    def main(self, control: Control, files: Sequence[str]) -> None:
        """
        Implements the incremental solving loop.
        """
        lib = self._lib
        inputs = []
        for path in files or ["-"]:
            if path == "-":
                inputs.append(sys.stdin.read())
            else:
                with open(path, encoding="utf-8") as handle:
                    inputs.append(handle.read())

        prg = Program(lib)
        future_sigs, program_parts = transform(lib, inputs, prg.add)
        control.join(prg)

        imain(lib, control, future_sigs, program_parts, None, self._imin, self._imax, self._istop)


def main() -> None:
    """
    Run the telingo application.
    """
    lib = Library()
    sys.exit(int(clingo_main(lib, sys.argv[1:], TelApp(lib))))
