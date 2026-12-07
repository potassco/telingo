# Development

To install the project in development mode, use the following command:

```bash
pip install -e .[dev]
```

To improve code quality, we use [nox] to run linters, type checkers, and unit
tests. We recommend installing nox using [pipx] to have it available globally.

```bash
# install
python -m pip install pipx
python -m pipx install nox

# run all sessions
nox

# list all sessions
nox -l

# run individual session
nox -s session_name

# run individual session (reuse install)
nox -Rs session_name

# run selected tests
nox -Rs test -- -k app
```

Note that the nox sessions create [editable] installs. In case there are
issues, try recreating environments by dropping the `-R` option. The
`nox -s dev` session creates a development environment in `.nox/dev`, which is
activated automatically by [direnv] via the provided `.envrc` file.

Until clingo 6 is released on PyPI, nox installs it from [test.pypi] via [uv].
To test against a local build of clingo, point uv to a directory with the
wheel:

```bash
UV_FIND_LINKS=path/to/wheels nox
```

We also provide a [pre-commit][pre] config to autoformat code upon commits. It
can be set up using the following commands:

```bash
python -m pipx install pre-commit
pre-commit install
```

## Documentation

The documentation is built with [zensical]. Install the documentation
dependencies with

```bash
pip install .[doc]
```

To run the documentation locally use the following command and click the
provided link to open it in the browser.

```bash
zensical serve
```

[direnv]: https://direnv.net/
[editable]: https://setuptools.pypa.io/en/latest/userguide/development_mode.html
[nox]: https://nox.thea.codes/en/stable/index.html
[pipx]: https://pypa.github.io/pipx/
[pre]: https://pre-commit.com/
[test.pypi]: https://test.pypi.org/
[uv]: https://docs.astral.sh/uv/
[zensical]: https://zensical.org/
