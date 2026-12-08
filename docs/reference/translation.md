# Head Translation

!!! warning "Use with care"

    Temporal formulas in rule heads are experimental. The translation is a
    proof of concept that can produce large programs, and it has seen little
    use in practice. This page documents the current state as a starting
    point for further development.

This page describes how *telingo* handles `&tel` atoms in rule heads. It is
background information: nothing here is needed to write temporal programs.

A temporal formula in a rule head can derive atoms at the current and at
future states. Since *clingo* cannot ground or solve such formulas directly,
*telingo* translates them in two phases:

1. **Before grounding**, the rule is rewritten so that grounding instantiates
   all atoms the formula can derive.
2. **After grounding**, each ground formula is translated step by step into
   ordinary rules.

As a running example, consider the program

```clingo
#program always.
d.

#program initial.
&tel { > (a & >* b) & c } :- d.
```

It derives `c` in the first state, `a` in the second state, and `b` in the
second and all later states.

## Before Grounding: Domains

To derive an atom with a rule, the atom has to be part of the ground program.
Atoms occurring only in temporal formulas would not be instantiated, so
*telingo* first determines for every positive atom in the formula the steps,
relative to the step of the rule, at which it can be derived. In the example:

| Atom | Steps         |
| ---- | ------------- |
| `c`  | 0             |
| `a`  | 1             |
| `b`  | 1 and later   |

Next operators shift the steps of their argument, and the formulas `>?`,
`>*`, and `>>` extend them to all later steps. Negated subformulas are skipped
because they never derive atoms.

The rule is then rewritten into the following rules, where `__t` is the
current step and `__S` the step of the original rule:

```clingo
__aux_0(__t) :- d(__t).
&__tel_head(__t) { > (a & >* b) & c } :- __aux_0(__t).

#external __false(__t).
c(__t) : __t-__S <= 0;
a(__t) : 1 <= __t-__S, __t-__S <= 1;
b(__t) : 1 <= __t-__S
    :- __aux_0(__S), __false(__t).
```

The auxiliary predicate `__aux_0` captures the body of the rule, including its
variables. The last rule makes the grounder instantiate `a`, `b`, and `c` for
the relevant steps. Since `__false` never becomes true, the rule itself never
derives anything.

## After Grounding: Unrolling

Each ground `&__tel_head` atom is translated at the step it was grounded for
and again at every later step. At each step, the formula is rewritten so that
only atoms of the current step remain in positive positions, and the result is
turned into rules:

1. **Shift**: subformulas referring to the current step are kept. All other
   subformulas, such as a next formula that has not been reached yet or an atom
   of an earlier step, become conditions that are checked like formulas in rule
   bodies. Recursive formulas like `>* b` are unrolled once into `b & >: >* b`.
2. **Unfold**: the shifted formula is converted into a conjunction of clauses.
3. **Add rules**: each clause becomes a rule whose body contains the head atom.
   The atoms of the clause form the head of the rule; the remaining parts of
   the clause appear negated in the body.

For the example, with `h` standing for the head atom, this yields:

| Step | Rules                                                                            |
| ---- | -------------------------------------------------------------------------------- |
| 0    | `c :- h.` and `:- h, not &tel { > (a & >* b) }.`                                  |
| 1    | `a :- h.`, `b :- h.`, `:- h, not &tel { >: >* b }.`, and `:- h, not &tel { < c }.` |
| 2    | `b :- h.`, `:- h, not &tel { >: >* b }.`, and conditions on earlier steps       |

Disjunctions are where the shifting matters. The program

```clingo
#program initial.
&tel { a | > b }.
```

becomes `a :- h, not &tel { > b }.` at step 0 and `b :- h, not &tel { < a }.`
at step 1. Each atom can be derived only if the other alternative does not
hold, giving the two answer sets with `a` in the first state or `b` in the
second state.

## Limitations

The translation is a proof of concept. It does not factor common
subformulas, keeps translating a formula at every step even if it can no
longer derive atoms, and unrolls subformulas that do not contain positive
atoms. Formulas in heads should therefore be kept small.
