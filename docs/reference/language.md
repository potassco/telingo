---
icon: material/clock-outline
---

# Temporal Language

The input language of *telingo* is the input language of *clingo* extended
with temporal operators. Atoms are evaluated in states, and the program is
solved over a finite trace of states.

## Program Parts

Rules are grouped into program parts determining the states they apply to:

| Directive            | States                            |
| -------------------- | --------------------------------- |
| `#program initial.`  | the first state                   |
| `#program always.`   | each state                        |
| `#program dynamic.`  | each state except the first state |
| `#program final.`    | the last state                    |

Rules before the first `#program` directive belong to the `initial` part.

## Past and Future Atoms

An atom prefixed with a prime refers to the previous state, for example
`'p(1)`, and an atom suffixed with a prime refers to the next state, for
example `p'(1)`. Any number of primes can be used. If both leading and
trailing primes are used, the lesser number of primes is removed from both
sides.

The initially operator `_` refers to the first state. For example, `_p` holds
if `p` holds in the initial state. It can be used wherever past atoms can be
used.

Atoms referring to the future are only accepted in heads of normal rules and
in constraints. Atoms referring to the past are only accepted in rule bodies
and negative rule heads.

```clingo
#program dynamic.
loaded :- 'loaded, not unloaded.   % loaded persists
#program always.
fire' :- load.                     % fire in the next state
```

## Temporal Formulas

Temporal formulas are written between the braces of theory atoms of form
`&tel { ... }`. They are accepted in constraints and behind default negation.
Formulas marked with :material-check: in the column *Head* can also be used in
`&tel` atoms in rule heads.

!!! warning

    Temporal formulas in rule heads are experimental and should be used with
    care. See [Head Translation](translation.md) for how they are translated
    and the current limitations.

The atoms `&initial` and `&final`, which hold in the first and the last state,
can be used anywhere in rule heads and bodies.

### Boolean Formulas

| Formula  | Meaning           | Head              |
| -------- | ----------------- | :---------------: |
| `a & b`  | conjunction       | :material-check:  |
| `a | b`  | disjunction       | :material-check:  |
| `a <- b` | left implication  |                   |
| `a -> b` | right implication |                   |
| `a <> b` | equivalence       |                   |
| `~ a`    | negation          | :material-check:  |

### Past Formulas

| Formula   | Meaning                         | Head |
| --------- | ------------------------------- | :--: |
| `< a`     | previous                        |      |
| `<: a`    | weak previous                   |      |
| `a <* b`  | trigger                         |      |
| `<* b`    | always before                   |      |
| `a <? b`  | since                           |      |
| `<? b`    | eventually before               |      |
| `a <; b`  | sequence: `a & (< b)`           |      |
| `a <:; b` | sequence: `a & (<: b)`          |      |
| `<< a`    | initially: `<* (~ &initial | a)` |      |

### Future Formulas

| Formula   | Meaning                         | Head              |
| --------- | ------------------------------- | :---------------: |
| `> a`     | next                            | :material-check:  |
| `>: a`    | weak next                       | :material-check:  |
| `a >* b`  | release                         | :material-check:  |
| `>* b`    | always after                    | :material-check:  |
| `a >? b`  | until                           | :material-check:  |
| `>? b`    | eventually after                | :material-check:  |
| `a ;> b`  | sequence: `a & (> b)`           | :material-check:  |
| `a ;>: b` | sequence: `a & (>: b)`          | :material-check:  |
| `>> a`    | finally: `>* (~ &final | a)`    |                   |

The operators `<`, `<:`, `>`, and `>:` also accept a number of steps as left
argument. For example, `2 > a` holds if `a` holds two states later.

### Constants

| Formula    | Meaning          | Head              |
| ---------- | ---------------- | :---------------: |
| `&true`    | true             | :material-check:  |
| `&false`   | `~ &true`        | :material-check:  |
| `&initial` | `~ < &true`      | :material-check:  |
| `&final`   | `~ > &true`      | :material-check:  |

## Conditions

The elements of `&tel` atoms are treated like conditional literals in
*clingo*. The rule `:- &tel { p(X) : q(X) }.` is equivalent to
`:- p(X) : q(X).`. Conditions are only supported in rule bodies.
