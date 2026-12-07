# telingo

*telingo* is a solver for temporal answer set programs. It extends the input
language of [clingo] with temporal operators referring to past and future
states and grounds and solves programs incrementally over a growing number of
states. As such, any *clingo* program is a valid *telingo* program, and all
*clingo* language features like aggregates can be used.

## Installation

*telingo* requires Python 3.11 or later and *clingo* 6:

```bash
pip install telingo
```

## Usage

```bash
telingo --help
telingo examples/simple/encoding.lp examples/simple/instance.lp
```

The following program executes one of the actions `shoot`, `load`, or `wait` in
each state. Atoms prefixed with a prime refer to the previous state:

```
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

Please refer to the [documentation] for the temporal language, the command
line, and the Python API.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md), [DEVELOPMENT.md](DEVELOPMENT.md), and
[DEPLOYMENT.md](DEPLOYMENT.md).

[clingo]: https://potassco.org/clingo/
[documentation]: https://potassco.org/telingo/docs/
