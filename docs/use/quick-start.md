---
icon: material/rocket-launch
---

# Quick Start

A temporal program describes how a system evolves over a sequence of states.
*telingo* unfolds states one after the other until it finds a trace satisfying
the program.

## A First Example

The following program executes one of the actions `shoot`, `load`, or `wait`
in each state and updates the fluents `loaded` and `unloaded` accordingly.
Atoms prefixed with a prime like `'loaded` refer to the previous state.

```clingo title="gun.lp"
#program dynamic.
shoot | load | wait.

loaded :- load.
loaded :- 'loaded, not unloaded.
unloaded :- shoot, 'loaded.
unloaded :- 'unloaded, not loaded.

:- load, 'loaded.

#program initial.
unloaded.
```

By default, *telingo* stops unfolding states as soon as an answer set is found.
Option `--tmin=2` makes it unfold at least two states:

```console
$ telingo --tmin=2 gun.lp
Solving...
Answer: 1
 State 0:
  unloaded
Solving...
Answer: 1
 State 0:
  unloaded
 State 1:
  unloaded
  wait
SATISFIABLE
```

For the first answer, there is only one state, the initial situation, where
the gun is unloaded. For the second answer, a second state has been unfolded
in which the shooter waits.

## Temporal Formulas

The following program extends the example above: the gun breaks if it is shot
twice without loading it in between. Its last constraint selects traces where
the loaded gun did not shoot because it broke.

```clingo title="broken.lp"
#program dynamic.
shoot | load | wait.

loaded :- load.
loaded :- 'loaded, not unloaded.
unloaded :- shoot, 'loaded, not broken.
unloaded :- 'unloaded, not loaded.

:- load, 'loaded.

broken :- shoot, not not &tel { <* unloaded & < <? shoot }.
broken :- 'broken.

#program initial.
unloaded.

:- &tel { >*(~loaded | ~shoot) }.
```

Running `telingo broken.lp` produces:

```console
$ telingo broken.lp
Solving...
Solving...
Solving...
Solving...
Solving...
Answer: 1
 State 0:
  unloaded
 State 1:
  shoot
  unloaded
 State 2:
  broken
  shoot
  unloaded
 State 3:
  broken
  load
  loaded
 State 4:
  broken
  loaded
  shoot
SATISFIABLE
```

The [language reference](../reference/language.md) lists all temporal
operators, and the [examples](../examples/index.md) show further temporal
programs.
