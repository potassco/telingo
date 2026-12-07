"""
Rewriting of temporal programs into incremental ASP programs.

Each atom gets an additional time parameter and program parts get the two
parameters `__t` and `__u`, where `__t` is the current time step. The examples
below omit the program directives and auxiliary statements added by
[transform][telingo.transformers.transform].

Atoms in the current state are evaluated at the current time step:

```
p :- q.  =>  p(__t) :- q(__t).
```

Atoms in the past refer to previous time steps:

```
p :- 'q.  =>  p(__t) :- q(__t+(-1)).
```

Atoms in the future in normal rule heads are replaced by auxiliary atoms:

```
p'.  =>  __future_p(1,__t+1).
```

together with the rule

```
#program always(__t,__u).
p(__t) :- __future_p(1,__t).
```

and the future signature `("__future_p", 2, True)`, whose atoms referring to
time steps after the horizon have to be assumed false.

Constraints referring to the future are moved into two additional program
parts:

```
#program always. :- p''.
```

becomes

```
#program always_0_1(__t,__u).
 :- p(__t+2); __final(__u).
#program always_2(__t,__u).
 :- p(__t+2).
```

The first part has to be regrounded for the time steps `__t-1` and `__t-2`
while the second part is grounded once the constraint no longer refers past
the horizon:

```
[("always", "always_0_1", range(0, 2)), ("always", "always_2", range(2, 3))]
```
"""

from collections.abc import Callable, Iterable, Sequence
from textwrap import dedent
from typing import TypeAlias

from clingo.ast import parse_string
from clingo.ast.body import BodySimpleLiteral
from clingo.ast.head import HeadSimpleLiteral
from clingo.ast.literals import LiteralSymbolic, Sign
from clingo.ast.statements import Statement, StatementProgram, StatementRule, StatementShowSignature, StatementTheory
from clingo.ast.terms import (
    ArgumentTuple,
    Term,
    TermFunction,
    TermSymbolic,
    TermUnaryOperation,
    TermVariable,
    UnaryOperator,
)
from clingo.core import Library
from clingo.symbol import Number

from .program import ConstraintParts, ProgramTransformer
from .term import FuturePredicate
from .transformer import (
    external,
    g_future_prefix,
    g_time_parameter_name,
    g_time_parameter_name_alt,
    g_variable_prefix,
    make_location,
    time_term,
)

__all__ = ["FutureSignature", "ProgramPart", "transform"]

FutureSignature: TypeAlias = tuple[str, int, bool]
"""The name, arity, and sign of a predicate referring to the future."""
ProgramPart: TypeAlias = tuple[str, str, range]
"""
A program part to ground given by its root part, name, and the range of time
steps it has to be grounded for relative to the current horizon.
"""

THEORY = dedent("""\
    #theory tel {
        formula_body  {
            &   : 7, unary;         % prefix for keywords
            -   : 7, unary;         % classical negation
            +   : 6, binary, left;  % arithmetic +
            -   : 6, binary, left;  % arithmetic -
            ~   : 5, unary;         % negation
            <   : 5, unary;         % previous
            <   : 5, binary, right; % n x previous
            <:  : 5, unary;         % weak previous
            <:  : 5, binary, right; % n x weak previous
            <?  : 5, unary;         % eventually-
            <*  : 5, unary;         % always-
            <<  : 5, unary;         % initially
            >   : 5, unary;         % next
            >   : 5, binary, right; % n x next
            >:  : 5, unary;         % weak next
            >:  : 5, binary, right; % n x weak next
            >?  : 5, unary;         % eventually+
            >*  : 5, unary;         % always+
            >>  : 5, unary;         % finally
            >*  : 4, binary, left;  % release
            >?  : 4, binary, left;  % until
            <*  : 4, binary, left;  % trigger
            <?  : 4, binary, left;  % since
            &   : 3, binary, left;  % and
            |   : 2, binary, left;  % or
            <-  : 1, binary, left;  % left implication
            ->  : 1, binary, left;  % right implication
            <>  : 1, binary, left;  % equivalence
            ;>  : 0, binary, right; % sequence next
            ;>: : 0, binary, right; % sequence weak next
            <;  : 0, binary, left;  % sequence previous
            <:; : 0, binary, left   % sequence weak previous
        };
        formula_head  {
            &   : 7, unary;         % prefix for keywords
            -   : 7, unary;         % classical negation
            +   : 6, binary, left;  % arithmetic +
            -   : 6, binary, left;  % arithmetic -
            ~   : 5, unary;         % negation
            >   : 5, unary;         % next
            >   : 5, binary, right; % n x next
            >:  : 5, unary;         % weak next
            >:  : 5, binary, right; % n x weak next
            >?  : 5, unary;         % eventually+
            >*  : 5, unary;         % always+
            >>  : 5, unary;         % finally
            >*  : 4, binary, left;  % release
            >?  : 4, binary, left;  % until
            &   : 3, binary, left;  % and
            |   : 2, binary, left;  % or
            ;>  : 0, binary, right; % sequence next
            ;>: : 0, binary, right  % sequence weak next
        };
        &tel/1 : formula_body, body;
        &__tel_head/1 : formula_body, head
    }.
    #theory del {
        formula_body  {
            &   : 7, unary;         % prefix for keywords
            ?   : 4, unary;         % check
            *   : 3, unary;         % kleene star
            +   : 2, binary, left;  % choice
            ;;  : 1, binary, left;  % sequence
            .>? : 0, binary, right; % diamond (eventually)
            .>* : 0, binary, right  % box (always)
        };
        &del/1 : formula_body, body
    }.
    """)


def transform(
    lib: Library, inputs: Iterable[str], callback: Callable[[Statement], object]
) -> tuple[list[FutureSignature], list[ProgramPart]]:
    """
    Transform the given temporal programs into an incremental ASP program.

    Args:
        lib: The library to store symbols in.
        inputs: The temporal programs in string form.
        callback: Callback receiving the rewritten statements.

    Returns:
        The signatures of future predicates whose atoms have to be assumed
        false if they refer to time steps after the horizon, and the program
        parts to ground in each step.
    """
    loc = make_location(lib)
    future_predicates: set[FuturePredicate] = set()
    constraint_parts: ConstraintParts = {}
    time = time_term(lib, loc)
    params = [g_time_parameter_name, g_time_parameter_name_alt]

    def program(name: str) -> None:
        callback(StatementProgram(lib, loc, name, params))

    def literal(atom: Term) -> LiteralSymbolic:
        return LiteralSymbolic(lib, loc, Sign.NoSign, atom)

    def function(name: str, arguments: Sequence[Term]) -> TermFunction:
        return TermFunction(lib, loc, name, [ArgumentTuple(lib, arguments)])

    # apply transformer to program
    aux_rules: list[Statement] = []
    transformer = ProgramTransformer(lib, future_predicates, constraint_parts, aux_rules)

    def append(stm: Statement) -> None:
        ret = transformer.transform(stm)
        if ret is not None:
            callback(ret)

    for i in inputs:
        parse_string(lib, i, append)
    if aux_rules:
        program("always")
        for rule in aux_rules:
            callback(rule)

    # add auxiliary rules for future predicates
    future_sigs: list[FutureSignature] = []
    if future_predicates:
        program("always")
        for name, arity, positive, shift in sorted(future_predicates):
            variables = [TermVariable(lib, loc, f"{g_variable_prefix}{i}") for i in range(arity)]
            s = TermSymbolic(lib, loc, Number(lib, shift))

            p_current: Term = function(name, [*variables, time])
            f_current: Term = function(g_future_prefix + name, [*variables, s, time])
            if not positive:
                p_current = TermUnaryOperation(lib, loc, UnaryOperator.Minus, p_current)
                f_current = TermUnaryOperation(lib, loc, UnaryOperator.Minus, f_current)
            callback(
                StatementRule(
                    lib, loc, HeadSimpleLiteral(lib, literal(p_current)), [BodySimpleLiteral(lib, literal(f_current))]
                )
            )
            future_sigs.append((g_future_prefix + name, arity + 2, positive))

    # gather rules for constraints referring to the future
    reground_parts: list[ProgramPart] = []
    for (name, shift), rules in constraint_parts.items():
        assert shift > 0
        # parts to be regrounded
        part = f"{name}_0_{shift - 1}"
        program(part)
        for rule, _ in rules:
            callback(rule)
        reground_parts.append((name, part, range(shift)))
        # parts that no longer have to be regrounded
        last_part = f"{name}_{shift}"
        program(last_part)
        for _, rule in rules:
            callback(rule)
        reground_parts.append((name, last_part, range(shift, shift + 1)))

    program("initial")
    callback(StatementRule(lib, loc, HeadSimpleLiteral(lib, literal(function("__initial", [time]))), []))
    program("always")
    callback(external(lib, loc, function("__final", [time]), []))

    reground_parts.append(("always", "always", range(1)))
    reground_parts.append(("dynamic", "dynamic", range(1)))
    reground_parts.append(("initial", "initial", range(1)))

    # hide auxiliary atoms
    hidden = {("__initial", 1, True), ("__final", 1, True), *future_sigs}
    hidden.update((name, arity, True) for name, arity in transformer.aux_signatures)
    for name, arity, positive in sorted(hidden):
        callback(StatementShowSignature(lib, loc, name, arity, not positive, False))

    def theory(stm: Statement) -> None:
        if isinstance(stm, StatementTheory):
            callback(stm)

    parse_string(lib, THEORY, theory)

    return future_sigs, reground_parts
