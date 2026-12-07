---
icon: material/routes
---

# Dynamic Logic

Dynamic formulas are written between the braces of theory atoms of form
`&del { ... }`. They are accepted in constraints and behind default negation.

Dynamic formulas are built with the box and diamond operators over path
expressions:

| Formula    | Meaning                           |
| ---------- | --------------------------------- |
| `p .>* q`  | box `[p] q`: always along `p`     |
| `p .>? q`  | diamond `<p> q`: eventually along `p` |

Path expressions are built with the following operators:

| Expression | Meaning                     |
| ---------- | --------------------------- |
| `* p`      | Kleene star                 |
| `? a`      | test                        |
| `p + q`    | choice                      |
| `p ;; q`   | sequence                    |
| `&true`    | one step                    |

!!! warning
    Path expressions have to be in [normal
    form](https://www.cs.uni-potsdam.de/wv/publications/DBLP_conf/lpnmr/CabalarDS19.pdf).

## Examples

| Dynamic formula               | Notation         |
| ----------------------------- | ---------------- |
| `&del{ *(?a ;; &true) .>? b }` | `<(a?;T)*> b`   |
| `&del{ ?a + ?b .>* c }`        | `[a? + b?] c`   |

```clingo
#program initial.
% b eventually holds and a holds in all states before
:- not &del{ *(?a ;; &true) .>? b }.
```
