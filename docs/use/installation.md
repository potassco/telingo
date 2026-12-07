---
icon: material/wrench
---

# Installation

*telingo* requires Python 3.11 or later and *clingo* 6.

!!! note "Release candidate"

    *telingo* 3 and *clingo* 6 are currently only available as pre-releases on
    [TestPyPI](https://test.pypi.org/project/telingo/). The version on
    [PyPI](https://pypi.org/project/telingo/) is *telingo* 2, which works with
    *clingo* 5 and is not covered by this documentation.

Install the release candidate from TestPyPI, taking all other dependencies
from PyPI:

```console
pip install --pre --index-url https://test.pypi.org/simple/ --extra-index-url https://pypi.org/simple/ telingo
```

Once *telingo* 3 is released, it can be installed from PyPI:

```console
pip install telingo
```

A successful installation makes the `telingo` command available:

```console
telingo --version
```

## Installing from Source

To install the latest development version, clone the
[repository](https://github.com/potassco/telingo) and install it from its root
directory. Until *clingo* 6 is released on PyPI, it has to be taken from
TestPyPI:

```console
pip install --extra-index-url https://test.pypi.org/simple/ .
```

See the [development guide](../community/DEVELOPMENT.md) for setting up a
development environment.
