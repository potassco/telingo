# telingo

*telingo* is a solver for temporal answer set programs. It extends the input
language of [clingo] with temporal operators referring to past and future
states and grounds and solves programs incrementally over a growing number of
states. As such, any *clingo* program is a valid *telingo* program, and all
*clingo* language features like aggregates can be used.

## Installation

*telingo* requires Python 3.11 or later and *clingo* 6. Both are currently
pre-releases available on [TestPyPI](https://test.pypi.org/project/telingo/):

```bash
pip install --pre --index-url https://test.pypi.org/simple/ --extra-index-url https://pypi.org/simple/ telingo
```

The version on PyPI is still *telingo* 2 for *clingo* 5.

## Usage

```bash
telingo --help
telingo examples/river-crossing/encoding.lp
```

The example solves the classic river crossing puzzle where a farmer has to
bring a fox, a goose, and a bag of beans across a river without anything being
eaten. Its transitions are described in the `dynamic` part, where atoms
prefixed with a prime refer to the previous state:

```
#program dynamic.
% Choose moving at most one item along with the farmer
0 {move(X):item(X)} 1.
move(farmer).

% Effect and frame axioms
at(X,B) :- 'at(X,A), move(X), route(A,B).
at(X,A) :- 'at(X,A), not move(X).
```

Please refer to the [documentation] for the temporal language, the command
line, and the Python API.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md), [DEVELOPMENT.md](DEVELOPMENT.md), and
[DEPLOYMENT.md](DEPLOYMENT.md).

[clingo]: https://potassco.org/clingo/
[documentation]: https://docs.potassco.org/telingo/
