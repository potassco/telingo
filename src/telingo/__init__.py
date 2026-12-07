"""
Translate and solve temporal logic programs.

The main entry points are [transform][telingo.transform], which rewrites
temporal programs into incremental ASP programs, [imain][telingo.imain], which
grounds and solves them step by step, and [TelApp][telingo.TelApp], which
combines both into a clingo application.
"""

import sys
from collections.abc import Callable, Iterable, Sequence
from importlib.metadata import PackageNotFoundError, version
from textwrap import dedent
from typing import Literal, TypeAlias

from clingo.app import App, AppOptions
from clingo.ast import Program
from clingo.backend import ExternalType
from clingo.control import Control
from clingo.core import Library
from clingo.solve import Model, SolveResult
from clingo.symbol import Function, Number

from .theory import Theory
from .transformers import FutureSignature, ProgramPart, transform

__all__ = ["ModelCallback", "StopCriterion", "TelApp", "imain", "transform"]

try:
    __version__ = version("telingo")
except PackageNotFoundError:  # nocoverage
    __version__ = "0.0.0"

ModelCallback: TypeAlias = Callable[[Model, int], bool | None]
"""A callback receiving a model and the horizon it was found at."""

StopCriterion: TypeAlias = Literal["SAT", "UNSAT", "UNKNOWN"]
"""The solve result at which the incremental solving loop stops."""


def _set_external(lib: Library, prg: Control, name: str, step: int, value: ExternalType) -> None:
    """
    Set the truth value of the external atom `name(step)`.
    """
    atom = prg.base.get(Function(lib, name, [Number(lib, step)]))
    if atom is not None:
        with prg.backend as backend:
            backend.external(atom.literal, value)


def _bind_horizon(on_model: ModelCallback, horizon: int) -> Callable[[Model], bool | None]:
    """
    Bind the horizon to the given model callback.
    """
    return lambda model: on_model(model, horizon)


def _in_scope(root_name: str, step: int) -> bool:
    """
    Check whether a program part with the given root applies to the given step.
    """
    match root_name:
        case "initial":
            return step == 0
        case "dynamic":
            return step > 0
        case _:
            return step >= 0


def _stop(ret: SolveResult, istop: StopCriterion) -> bool:
    """
    Check whether the stop criterion is met by the given solve result.
    """
    match istop:
        case "SAT":
            return ret.satisfiable
        case "UNSAT":
            return ret.unsatisfiable
        case "UNKNOWN":
            return ret.unknown


def imain(
    lib: Library,
    prg: Control,
    future_sigs: Iterable[FutureSignature],
    program_parts: Iterable[ProgramPart],
    on_model: ModelCallback | None = None,
    imin: int = 0,
    imax: int | None = None,
    istop: StopCriterion = "SAT",
) -> None:
    """
    Run the incremental solving loop on a transformed program.

    In each step, the program parts are grounded for the current horizon and
    the program is solved. Each part is given by a triple `(root, name, range)`
    where root is either `"initial"` (time step 0), `"always"` (all time
    steps), or `"dynamic"` (time steps after 0) and range contains the offsets
    relative to the horizon at which the part has to be grounded. For example,
    a part with range `[0, 1]` and root `"always"` is grounded at the horizon
    and, if the horizon is greater than 0, at the horizon minus one.

    Atoms over the given future signatures whose time parameter refers to a
    time step after the horizon are assumed false. For example, given
    `("p", 2, True)`, atom `p(x,1)` is assumed false in step 0 but not in the
    following steps.

    Args:
        lib: The library to store symbols in.
        prg: The control object holding the transformed program.
        future_sigs: The signatures of predicates referring to the future.
        program_parts: The program parts to ground.
        on_model: An optional callback receiving models and the current
            horizon.
        imin: The minimum number of steps.
        imax: The maximum number of steps.
        istop: The stop criterion (one of `"SAT"`, `"UNSAT"`, or `"UNKNOWN"`).
    """
    thy = Theory(lib)
    future_sigs = list(future_sigs)
    program_parts = list(program_parts)
    step = 0
    while imax is None or step < imax:
        parts = []
        for root_name, part_name, rng in program_parts:
            for i in rng:
                if _in_scope(root_name, step - i):
                    parts.append((part_name, [Number(lib, step - i), Number(lib, step)]))
        if step > 0:
            _set_external(lib, prg, "__final", step - 1, ExternalType.Release)
        prg.ground(parts)
        thy.translate(step, prg)
        _set_external(lib, prg, "__final", step, ExternalType.True_)
        assumptions = []
        for sig in future_sigs:
            for sym, atom in prg.base.get(sig, {}).items():
                if sym.arguments[-1].number > step:
                    assumptions.append(-atom.literal)
        callback = None if on_model is None else _bind_horizon(on_model, step)
        ret = prg.solve(on_model=callback, assumptions=assumptions)
        step += 1
        if step >= imin and _stop(ret, istop):
            break


class TelApp(App):
    """
    Application object as accepted by `clingo.app.clingo_main`.

    Rewrites the incoming temporal logic programs into incremental ASP programs
    and solves them.
    """

    def __init__(self, lib: Library) -> None:
        """
        Create the application storing symbols in the given library.
        """
        super().__init__("telingo", __version__)
        self._lib = lib
        self._imin = 0
        self._imax: int | None = None
        self._istop: StopCriterion = "SAT"

    def _parse_imin(self, value: str) -> None:
        self._imin = int(value)
        if self._imin < 0:
            raise ValueError("tmin must be non-negative")

    def _parse_imax(self, value: str) -> None:
        self._imax = int(value)
        if self._imax < 0:
            raise ValueError("tmax must be non-negative")

    def _parse_istop(self, value: str) -> None:
        istop = value.upper()
        if istop not in ("SAT", "UNSAT", "UNKNOWN"):
            raise ValueError("tstop must be one of sat, unsat, or unknown")
        self._istop = istop

    def register_options(self, options: AppOptions) -> None:
        """
        Register the telingo options and set clasp's output options.
        """
        # let clasp print the atoms of a model grouped by state
        options.set_default_value("out-step", "last:State")
        options.set_default_value("out-pred-sep", "\n")
        group = "Telingo Options"
        options.add(group, "tmin", "Minimum number of solving steps [0]", self._parse_imin, argument="<n>")
        options.add(group, "tmax", "Maximum number of solving steps []", self._parse_imax, argument="<n>")
        options.add(
            group,
            "tstop",
            dedent("""\
            Stop criterion [sat]
                  <arg>: {sat|unsat|unknown}"""),
            self._parse_istop,
        )

    def main(self, control: Control, files: Sequence[str]) -> None:
        """
        Transform the given files and run the incremental solving loop.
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
