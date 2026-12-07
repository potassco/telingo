"""
This module is responsible for visiting and rewriting a programs AST to account
for temporal operators.

Handling of normal atoms
========================
The temporal program

  p :- q.

becomes

  p(t) :- q(t).

Handling of past atoms in the body
==================================
The temporal program

  p :- 'q.

becomes

  p(t) :- q(t-1).

Handling of future atoms in the head
====================================
The temporal program

  p'.

referring to the future in a normal rule head is rewritten into the following
ASP program:

  f_p(1,t+1).

with auxiliary rules

  #program always(t).
  p(t) :- f_p(1,t).

and future signatures [('f_p', 2, True)] whose atoms have to be set to False if
referring to the future.

Handling of constraints referring to the future
===============================================
The temporal program

  :- p''.

is rewritten into

  #program always(t).
  #program always_0_1(t,u).
  :- p((t+2)); __final(u).
  #program always_2(t,u).
  :- p((t+2)).

where the constraint is removed from the always part and put into two
additional program parts which have to be grounded for time points t, t-1, and
t-2 as given by the last return value:

  [('always', 'always_0_1', range(0, 2)),
   ('always', 'always_2',   range(2, 3))]

Functions:
transform -- transforms telingo programs into incremental ASP
"""

from collections.abc import Callable, Iterable
from textwrap import dedent

from clingo.ast import parse_string
from clingo.ast.body import BodySimpleLiteral
from clingo.ast.head import HeadSimpleLiteral
from clingo.ast.literals import LiteralSymbolic, Sign
from clingo.ast.statements import StatementProgram, StatementRule, StatementShowSignature
from clingo.ast.terms import (
    ArgumentTuple,
    TermFunction,
    TermSymbolic,
    TermUnaryOperation,
    TermVariable,
    UnaryOperator,
)
from clingo.core import Library
from clingo.symbol import Number

from .program import ProgramTransformer
from .transformer import (
    external,
    g_future_prefix,
    g_time_parameter_name,
    g_time_parameter_name_alt,
    g_variable_prefix,
    make_location,
    time_term,
)

__all__ = ["transform"]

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


def transform(lib: Library, inputs: Iterable[str], callback: Callable) -> tuple[list, list]:
    """
    Transforms the given temporal programs in string form into an ASP program.

    Returns the future predicates whose atoms have to be set to false if
    referring to the future, and program parts that have to be regrounded if
    there are constraints referring to the future.

    Arguments:
    lib      -- The library to store symbols in.
    inputs   -- The list of inputs.
    callback -- Callback for rewritten statements.
    """
    loc = make_location(lib)
    future_predicates = set()
    constraint_parts = {}
    time = time_term(lib, loc)
    params = [g_time_parameter_name, g_time_parameter_name_alt]

    def program(name):
        callback(StatementProgram(lib, loc, name, params))

    def literal(atom):
        return LiteralSymbolic(lib, loc, Sign.NoSign, atom)

    def function(name, arguments):
        return TermFunction(lib, loc, name, [ArgumentTuple(lib, arguments)])

    # apply transformer to program
    aux_rules = []
    transformer = ProgramTransformer(lib, future_predicates, constraint_parts, aux_rules)

    def append(stm):
        stm = transformer.transform(stm)
        if stm is not None:
            callback(stm)

    for i in inputs:
        parse_string(lib, i, append)
    if aux_rules:
        program("always")
        for rule in aux_rules:
            callback(rule)

    # add auxiliary rules for future predicates
    future_sigs = []
    if future_predicates:
        program("always")
        for name, arity, positive, shift in sorted(future_predicates):
            variables = [TermVariable(lib, loc, f"{g_variable_prefix}{i}") for i in range(arity)]
            s = TermSymbolic(lib, loc, Number(lib, shift))

            def add_sign(atom):
                return atom if positive else TermUnaryOperation(lib, loc, UnaryOperator.Minus, atom)

            p_current = add_sign(function(name, [*variables, time]))
            f_current = add_sign(function(g_future_prefix + name, [*variables, s, time]))
            callback(StatementRule(lib, loc, HeadSimpleLiteral(lib, literal(p_current)),
                                   [BodySimpleLiteral(lib, literal(f_current))]))
            future_sigs.append((g_future_prefix + name, arity + 2, positive))

    # gather rules for constraints referring to the future
    reground_parts = []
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

    def no_program(stm):
        if not isinstance(stm, StatementProgram):
            callback(stm)

    parse_string(lib, THEORY, no_program)

    return future_sigs, reground_parts
