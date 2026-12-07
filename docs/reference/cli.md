---
icon: material/code-greater-than
---

# Command Line

The `telingo` command reads temporal programs from the given files, or from
standard input if no files are given, and solves them incrementally:

```console
telingo [options] [files]
```

In each step, *telingo* unfolds one more state, grounds the program for the
new state, and solves it. *telingo* accepts all options of *clingo*; run
`telingo --help` for a complete list.

## Telingo Options

| Option          | Description                                              | Default |
| --------------- | -------------------------------------------------------- | ------- |
| `--tmin=<n>`    | Minimum number of solving steps                          | `0`     |
| `--tmax=<n>`    | Maximum number of solving steps                          | none    |
| `--tstop=<arg>` | Stop criterion: `sat`, `unsat`, or `unknown`             | `sat`   |

By default, *telingo* stops as soon as a step is satisfiable. For example,
`telingo --tmin=3 --tmax=10 0 file.lp` unfolds at least three and at most ten
states and computes all answer sets in each step.

!!! note
    The options `--imin`, `--imax`, and `--istop` belong to *clingo*'s own
    incremental mode and have no effect on *telingo*.

## Output

The atoms of a model are printed grouped by state using *clasp*'s output
options, which *telingo* sets to `--out-step=last:State` and
`--out-pred-sep=\n` by default:

```console
Answer: 1
 State 0:
  unloaded
 State 1:
  shoot
  unloaded
```

States after the last state containing an atom are not printed. Use
`#show` directives to select the atoms to print. Their arities refer to the
atoms as written in the temporal program, for example `#show loaded/0.`
