# Changes

## telingo-3.0.0

- port to clingo 6 (requires Python 3.11 or later)
- rename options `--imin`, `--imax`, and `--istop` to `--tmin`, `--tmax`, and
  `--tstop` because clingo 6 provides its own incremental mode options
- print states using clasp's `--out-step` option; trailing states without atoms
  are no longer printed
- bump the arity of `#defined` directives like for `#show` and `#project`
- report an error for negative step counts in temporal formulas
- fix crashes for atoms with arguments and `&false` used as paths in dynamic
  formulas
- fix release formulas nested in head formulas, which were treated like until
  formulas
- fix recursion errors for past formulas first needed at a late step
- switch to `pyproject.toml` based packaging following the Potassco Python
  project template (nox, ruff, ty, and pre-commit)
- drop Ubuntu PPA and conda packages
- add documentation built with zensical

## telingo-2.1.3

- fix tests for clingo 5.7.0

## telingo-2.1.1

- fix issues with application

## telingo-2.1.0

- port to clingo 5.5.0

## telingo-2.0.0

- add extension to handle dynamic formulas in constraints
