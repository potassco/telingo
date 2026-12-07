---
icon: material/lightbulb-on
---

# Examples

The [examples folder](https://github.com/potassco/telingo/tree/master/examples)
of the repository contains the following temporal programs:

| Example                                   | Description                                     |
| ----------------------------------------- | ----------------------------------------------- |
| [Simple example](simple.md)               | Shooting with a gun that may fail              |
| [Towers of Hanoi](hanoi.md)               | Moving disks between pegs                       |
| [Logistics](logistics.md)                 | Transporting packages with trucks and airplanes |
| [Monkey and banana](monkey.md)            | A classic planning problem                      |
| [J Moore's problem](moore.md)             | Reasoning with basic and complex operators      |
| [Fox, goose and bag of beans](river-crossing.md) | A river crossing puzzle                  |

Each example can be run by passing its files to `telingo`, for example:

```console
telingo examples/simple/encoding.lp examples/simple/instance.lp
```
