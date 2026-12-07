from clingo.ast import parse_string
from clingo.ast.terms import TermSymbolic
from clingo.core import Library
from clingo.symbol import SymbolType

from telingo.transformers import head as th

LIB = Library()


def parse_formula(s):
    ret = []
    parse_string(LIB, f"&tel{{{s}}}.", ret.append)
    return ret[-1].head


def parse_atom(s):
    return parse_formula(s).elements[0].tuple[0]


def theory_term_to_atom(s, positive=True):
    return str(th.theory_term_to_atom(LIB, parse_atom(s), positive))


def transform_theory_atom(s):
    atom, ranges = th.transform_theory_atom(LIB, parse_formula(s))

    def tostr(x):
        if isinstance(x, TermSymbolic) and x.symbol.type == SymbolType.Number:
            return x.symbol.number
        return str(x)

    return (str(atom), [((tostr(l), tostr(r)), [str(a) for a in atms]) for (l, r), atms in ranges])


def transform(s):
    atom, rules = th.HeadTransformer(LIB).transform(parse_formula(s))
    return (str(atom), [str(rule).replace(". [false]", ".") for rule in rules])


class TestHead:
    def test_atom(self):
        assert theory_term_to_atom("a(1+2)") == "a(3,__t)"
        assert theory_term_to_atom("a(1+a)") == "a(1+a,__t)"
        assert theory_term_to_atom("a") == "a(__t)"
        assert theory_term_to_atom("-a") == "-a(__t)"
        assert theory_term_to_atom("- -a") == "a(__t)"
        assert theory_term_to_atom("a", False) == "-a(__t)"
        assert theory_term_to_atom("-a", False) == "a(__t)"
        assert theory_term_to_atom("a(X)") == "a(X,__t)"
        assert theory_term_to_atom("a(X,x)") == "a(X,x,__t)"
        assert theory_term_to_atom("a(X,-x)") == "a(X,-x,__t)"

    def test_formula(self):
        assert transform_theory_atom(">a") == ("&__tel_head(__t) { (> a) }", [((1, 1), ["a(__t)"])])
        assert transform_theory_atom(">:a") == ("&__tel_head(__t) { (>: a) }", [((1, 1), ["a(__t)"])])
        assert transform_theory_atom("2>a") == ("&__tel_head(__t) { (2 > a) }", [((2, 2), ["a(__t)"])])
        assert transform_theory_atom("(-2)>a") == ("&__tel_head(__t) { ((- 2) > a) }", [((-2, -2), ["a(__t)"])])
        assert transform_theory_atom("a>?b") == ("&__tel_head(__t) { (a >? b) }", [((0, "#sup"), ["a(__t)", "b(__t)"])])
        assert transform_theory_atom("> (a >? > b)") == (
            "&__tel_head(__t) { (> (a >? (> b))) }",
            [((1, "#sup"), ["a(__t)"]), ((2, "#sup"), ["b(__t)"])],
        )
        assert transform_theory_atom("~a") == ("&__tel_head(__t) { (~ a) }", [])
        assert transform_theory_atom("~ ~a") == ("&__tel_head(__t) { (~ (~ a)) }", [])
        assert transform_theory_atom("a & b") == ("&__tel_head(__t) { (a & b) }", [((0, 0), ["a(__t)", "b(__t)"])])
        assert transform_theory_atom("a | b") == ("&__tel_head(__t) { (a | b) }", [((0, 0), ["a(__t)", "b(__t)"])])
        assert transform_theory_atom("a ;> b") == (
            "&__tel_head(__t) { (a ;> b) }",
            [((0, 0), ["a(__t)"]), ((1, 1), ["b(__t)"])],
        )
        assert transform_theory_atom("a ;>: b") == (
            "&__tel_head(__t) { (a ;>: b) }",
            [((0, 0), ["a(__t)"]), ((1, 1), ["b(__t)"])],
        )
        assert transform_theory_atom("&true") == ("&__tel_head(__t) { (& true) }", [])
        assert transform_theory_atom("&false") == ("&__tel_head(__t) { (& false) }", [])
        assert transform_theory_atom("&final") == ("&__tel_head(__t) { (& final) }", [])
        assert transform_theory_atom("&initial") == ("&__tel_head(__t) { (& initial) }", [])
        assert transform_theory_atom(">>a") == ("&__tel_head(__t) { (>> a) }", [((0, "#sup"), ["a(__t)"])])
        assert transform_theory_atom("2+X>a") == ("&__tel_head(__t) { ((2 + X) > a) }", [(("2+X", "2+X"), ["a(__t)"])])

        assert transform_theory_atom(">a | > > a") == (
            "&__tel_head(__t) { ((> a) | (> (> a))) }",
            [((1, 2), ["a(__t)"])],
        )
        assert transform_theory_atom(">a | >* a") == (
            "&__tel_head(__t) { ((> a) | (>* a)) }",
            [((0, "#sup"), ["a(__t)"])],
        )

    def test_interval_set(self):
        assert str(th.IntervalSet([(1, 1)])) == "{}"
        assert str(th.IntervalSet([(1, 2)])) == "{[1,2)}"
        assert str(th.IntervalSet([(1, 2), (3, 4)])) == "{[1,2),[3,4)}"
        assert str(th.IntervalSet([(1, 2), (3, 4), (-1, 0)])) == "{[-1,0),[1,2),[3,4)}"
        assert str(th.IntervalSet([(1, 2), (3, 4), (2, 3)])) == "{[1,4)}"
        assert str(th.IntervalSet([(1, 2), (3, 4), (5, 7), (0, 10)])) == "{[0,10)}"

        assert (0, 0) in th.IntervalSet([(1, 2), (3, 4)])
        assert (1, 2) in th.IntervalSet([(1, 2), (3, 4)])
        assert (3, 4) in th.IntervalSet([(1, 2), (3, 5)])
        assert (4, 5) in th.IntervalSet([(1, 2), (3, 5)])
        assert (1, 4) not in th.IntervalSet([(1, 2), (3, 4)])

    def test_variables(self):
        assert [str(v) for v in th.get_variables(LIB, parse_atom("p(X,Y) | a(X,Z)"))] == ["X", "Y", "Z"]

    def test_transform(self):
        assert transform("a") == (
            "__aux_0(__t)",
            [
                "#external __false(__t).",
                "&__tel_head(__t) { a } :- __aux_0(__t).",
                "a(__t): __t-__S<=0 :- __aux_0(__S); __false(__t).",
            ],
        )

        transformed = transform("> a | > > > b")
        assert transformed[0] == "__aux_0(__t)"
        assert transformed[1][0] == "#external __false(__t)."
        assert transformed[1][1] == "&__tel_head(__t) { ((> a) | (> (> (> b)))) } :- __aux_0(__t)."
        head_elements = transformed[1][2].split(" :- ")[0].split("; ")
        body = transformed[1][2].split(" :- ")[1]
        expected_head_elements = ["a(__t): 1<=__t-__S, __t-__S<=1", "b(__t): 3<=__t-__S, __t-__S<=3"]
        head_elements.sort()
        assert head_elements == expected_head_elements
        assert body == "__aux_0(__S); __false(__t)."
        assert transform("> >? a") == (
            "__aux_0(__t)",
            [
                "#external __false(__t).",
                "&__tel_head(__t) { (> (>? a)) } :- __aux_0(__t).",
                "a(__t): 1<=__t-__S :- __aux_0(__S); __false(__t).",
            ],
        )
