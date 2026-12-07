---
icon: material/rocket-launch
---

# Quick Start

A temporal program describes how a system evolves over a sequence of states.
*telingo* unfolds states one after the other until it finds a trace satisfying
the program.

## A First Example

A farmer wants to cross a river with a fox, a goose, and a bag of beans. The
boat is small and the farmer can take at most one item at a time. Left alone,
the fox eats the goose and the goose eats the beans. How does the farmer get
everything to the far bank?

A temporal program is divided into parts that apply to different states:

- `#program always.` applies to every state,
- `#program initial.` applies to the initial state only,
- `#program dynamic.` applies to every state except the initial one, and
- `#program final.` applies to the last state only.

Facts that never change go into the `always` part:

```clingo
#program always.
item(fox;beans;goose).
route(river_bank,far_bank). route(far_bank,river_bank).
eats(fox,goose). eats(goose,beans).
```

In the initial state, the farmer and all items are at the river bank:

```clingo
#program initial.
at(farmer,river_bank).
at(X,river_bank) :- item(X).
```

Every transition to a new state crosses the river. The farmer moves in each
step and may take one item along. Atoms prefixed with a prime like `'at(X,A)`
refer to the previous state. The effect axiom moves the farmer and the item to
the opposite bank, while the frame axiom keeps everything else where it was.
An item can only be taken along if it is on the same bank as the farmer:

```clingo
#program dynamic.
0 {move(X):item(X)} 1.
move(farmer).

at(X,B) :- 'at(X,A), move(X), route(A,B).
at(X,A) :- 'at(X,A), not move(X).

:- move(X), item(X), 'at(farmer,A), not 'at(X,A).
```

In every state, nothing can be at both banks, and nothing may be eaten:

```clingo
#program always.
:- at(X,A), at(X,B), A<B.
:- eats(X,Y), at(X,A), at(Y,A), not at(farmer,A).
```

Finally, everything has to be at the far bank:

```clingo
#program final.
:- at(X,river_bank).

#show move/1.
#show at/2.
```

The complete program is available as
[`examples/river-crossing/encoding.lp`](../examples/river-crossing.md).
*telingo* unfolds one state after the other until the `final` part can be
satisfied:

```console
$ telingo examples/river-crossing/encoding.lp
Solving...
Solving...
Solving...
Solving...
Solving...
Solving...
Solving...
Solving...
Answer: 1
 State 0:
  at(beans,river_bank) at(farmer,river_bank) at(fox,river_bank) at(goose,river_bank)
 State 1:
  at(beans,river_bank) at(farmer,far_bank) at(fox,river_bank) at(goose,far_bank)
  move(farmer) move(goose)
 State 2:
  at(beans,river_bank) at(farmer,river_bank) at(fox,river_bank) at(goose,far_bank)
  move(farmer)
 State 3:
  at(beans,far_bank) at(farmer,far_bank) at(fox,river_bank) at(goose,far_bank)
  move(beans) move(farmer)
 State 4:
  at(beans,far_bank) at(farmer,river_bank) at(fox,river_bank) at(goose,river_bank)
  move(farmer) move(goose)
 State 5:
  at(beans,far_bank) at(farmer,far_bank) at(fox,far_bank) at(goose,river_bank)
  move(farmer) move(fox)
 State 6:
  at(beans,far_bank) at(farmer,river_bank) at(fox,far_bank) at(goose,river_bank)
  move(farmer)
 State 7:
  at(beans,far_bank) at(farmer,far_bank) at(fox,far_bank) at(goose,far_bank)
  move(farmer) move(goose)
SATISFIABLE
```

The shortest solution needs seven crossings. The farmer first takes the goose
over and returns alone. Then the beans are brought over, but the goose has to
go back so that it does not eat them. After swapping the goose for the fox, the
farmer returns once more to fetch the goose.

## Temporal Formulas

Temporal formulas in `&tel` atoms refer to arbitrary states of a trace. For
example, the trace above brings the beans over first. Adding the following
constraint requires that the beans stay at the river bank *until* the fox has
reached the far bank:

```clingo title="fox-first.lp"
#program initial.
:- not &tel { at(beans,river_bank) >? at(fox,far_bank) }.
```

Running `telingo examples/river-crossing/encoding.lp fox-first.lp` yields the
other solution of the puzzle, where the fox crosses in state 3 and the beans in
state 5.

The [language reference](../reference/language.md) lists all temporal
operators, and the [examples](../examples/index.md) show further temporal
programs.
