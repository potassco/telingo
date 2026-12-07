---
icon: material/language-python
---

# Python API

*telingo* can also be used as a library. Function
[transform][telingo.transform] rewrites temporal programs into incremental
programs, and function [imain][telingo.imain] grounds and solves them step by
step:

```python
from clingo.ast import Program
from clingo.control import Control
from clingo.core import Library

import telingo

lib = Library()
ctl = Control(lib, ["0"])
prg = Program(lib)
future_sigs, parts = telingo.transform(lib, ["p. q'. #program dynamic. r :- 'p."], prg.add)
ctl.join(prg)
telingo.imain(lib, ctl, future_sigs, parts, lambda model, horizon: print(horizon, model), imin=2)
```

::: telingo

::: telingo.transformers
    options:
      members:
        - FutureSignature
        - ProgramPart
