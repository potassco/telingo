"""
Tests for error reporting and rarely used code paths.
"""

import unittest

from clingo.ast import Program, parse_string
from clingo.ast.statements import StatementRule
from clingo.ast.terms import (
    ArgumentTuple,
    TermFunction,
    TermSymbolic,
    TermUnaryOperation,
    TermVariable,
    UnaryOperator,
)
from clingo.control import Control
from clingo.core import Library, Location, Position
from clingo.symbol import Function, Number

from telingo import imain
from telingo.theory import head as hd
from telingo.transformers import THEORY, transform
from telingo.transformers import head as th
from telingo.transformers import program as pt
from telingo.transformers import term as tt
from telingo.transformers import transformer as tf

from .test_telingo import solve
from .test_transformers import transform_program, transform_term

LIB = Library()
LOC = tf.make_location(LIB)


def translate_head(s: str) -> list[str]:
    """
    Translate the head theory atoms of the given program bypassing the
    program transformer.
    """
    lib = Library(message_limit=0)
    ctl = Control(lib)
    prg = Program(lib)
    parse_string(lib, THEORY + s, prg.add)
    ctl.join(prg)
    ctl.ground()
    return [str(hd.translate_formula(lib, x, lambda y: y)) for x in ctl.base.theory]


class TestBodyErrors(unittest.TestCase):
    def assert_error(self, msg: str, prg: str) -> None:
        self.assertRaisesRegex(RuntimeError, msg, solve, f"#program initial. :- not {prg}.")

    def test_tel(self):
        self.assert_error("invalid atom", "&tel { -(p,q) }")
        self.assert_error("invalid temporal formula", "&tel { 1 }")
        self.assert_error("invalid temporal formula", "&tel { (p,q) }")
        self.assert_error("invalid temporal formula", "&tel { &(p(1)) }")
        self.assert_error("number expected", "&tel { x > p }")
        self.assert_error("invalid symbol", "&tel { p(&x) }")
        self.assert_error("invalid symbol", '&tel { p(-"s") }')

    def test_del(self):
        self.assert_error("invalid dynamic formula", "&del { ?p .>* 1 }")
        self.assert_error("invalid dynamic formula", "&del { ?(p+q) .>* r }")
        self.assert_error("invalid dynamic formula", "&del { ?(*p) .>* r }")
        self.assert_error("invalid dynamic formula", "&del { &(f(x)) .>* r }")
        self.assert_error("invalid dynamic formula", "&del { 1 .>* r }")
        self.assert_error("invalid dynamic formula", "&del { (p .>? q) .>* r }")
        self.assert_error("unknown identifier", "&del { &foo .>* r }")
        self.assert_error("unknown identifier", "&del { ?(&foo) .>* r }")
        self.assert_error("invalid dynamic formula", "&del { &(f(x)) }")
        self.assert_error("invalid dynamic formula", "&del { ?p }")
        self.assert_error("invalid dynamic formula", "&del { 1 }")
        self.assert_error("invalid dynamic formula", "&del { (p,q) }")
        self.assertEqual(solve("#program initial. :- not &del { p(1) }. p(1)."), [["p(1,0)"]])


class TestBody(unittest.TestCase):
    def test_path_atom(self):
        # atoms with arguments are treated like atoms without
        self.assertEqual(solve("#program initial. :- not &del{ p(1) .>? r }. p(1). r."), [])
        self.assertEqual(solve("#program initial. :- not &del{ p(1) .>? r }. p(1). r'."), [["r(1)", "p(1,0)"]])
        self.assertEqual(solve("#program initial. :- not &del{ ?p(1) .>? r }. p(1). r."), [["r(0)", "p(1,0)"]])

    def test_check_constant(self):
        self.assertEqual(solve("#program initial. :- not &del{ ?(&true) .>* r }."), [])
        self.assertEqual(solve("#program initial. :- not &del{ ?(&false) .>* r }."), [[]])

    def test_path_false(self):
        # there are no paths along &false
        self.assertEqual(solve("#program initial. :- not &del{ &false .>* r }."), [[]])
        self.assertEqual(solve("#program initial. :- not &del{ &false .>? r }."), [])

    def test_previous_next(self):
        # the inner next operator is translated within the horizon
        self.assertEqual(solve("{p}. #program initial. :- not &tel { > < > p }."), [["p(0)", "p(1)"], ["p(1)"]])

    def test_head_release(self):
        # release formulas nested in head formulas are translated as release
        # formulas when moved into rule bodies
        self.assertEqual(
            solve("&tel { (>: (>* &final)) | r }. #program final. p.", imin=3), [["p(0)"], ["p(1)"], ["p(2)", "r(0)"]]
        )

    def test_deep_past(self):
        # past formulas first needed at a late step must not recurse deeply
        lib = Library()
        ctl = Control(lib)
        prg = Program(lib)
        sigs, parts = transform(lib, ["#program always. {p}. #program initial. :- not &tel{ 1200 > (<* p) }."], prg.add)
        ctl.join(prg)
        horizons = []
        imain(lib, ctl, sigs, parts, lambda _, horizon: horizons.append(horizon), imin=1201)
        self.assertEqual(horizons[-1], 1200)

    def test_future_without_atoms(self):
        self.assertEqual(solve("p' :- q."), [[]])

    def test_foreign_theory(self):
        # theory atoms of other theories are ignored
        self.assertEqual(solve("#theory t { x { }; &a/0 : x, body }. q :- &a{}."), [[], ["q(0)"]])


class TestHeadErrors(unittest.TestCase):
    def test_transformer(self):
        for prg in (
            "&tel { -(a,b) }.",
            "&tel { &foo }.",
            "&tel { &(f(x)) }.",
            "&tel { 1 }.",
            "&tel { a : b }.",
            "&tel { (a,b) }.",
        ):
            self.assertRaisesRegex(RuntimeError, "invalid temporal formula in rule head", solve, prg)

    def test_theory(self):
        # head formulas are validated by the program transformer, the theory
        # has to check them when bypassing it
        for msg, prg in (
            ("invalid atom", "&__tel_head(0) { -(a,b) }."),
            ("invalid temporal formula", "&__tel_head(0) { a <> b }."),
            ("invalid temporal formula", "&__tel_head(0) { < a }."),
            ("unknown identifier", "&__tel_head(0) { &foo }."),
            ("invalid temporal formula", "&__tel_head(0) { &(f(x)) }."),
            ("invalid temporal formula", "&__tel_head(0) { 1 }."),
            ("invalid temporal formula", "{b}. &__tel_head(0) { a : b }."),
            ("invalid temporal formula", "&__tel_head(0) { a, b }."),
        ):
            self.assertRaisesRegex(RuntimeError, msg, translate_head, prg)
        self.assertEqual(translate_head("&__tel_head(0) { a; b }."), ["(a|b)@0"])


class TestTransformerErrors(unittest.TestCase):
    def test_term(self):
        self.assertRaisesRegex(RuntimeError, "finally operator cannot be used with primes", transform_term, "p_'")

    def test_term_ast(self):
        def transform(term):
            return str(tt.TermTransformer(LIB, set())(term, False, False, False))

        p = TermFunction(LIB, LOC, "p", [ArgumentTuple(LIB, [])])
        self.assertEqual(transform(TermSymbolic(LIB, LOC, Function(LIB, "p", [], False))), "-p(__t)")
        self.assertRaisesRegex(RuntimeError, "invalid atom", transform, TermSymbolic(LIB, LOC, Number(LIB, 1)))
        self.assertRaisesRegex(RuntimeError, "invalid atom", transform, TermVariable(LIB, LOC, "X"))
        neg = TermUnaryOperation(LIB, LOC, UnaryOperator.Negation, p)
        self.assertRaisesRegex(RuntimeError, "invalid atom", transform, neg)

    def test_theory_name(self):
        self.assertEqual(pt._theory_name(TermSymbolic(LIB, LOC, Function(LIB, "tel", []))), "tel")
        self.assertIsNone(pt._theory_name(TermSymbolic(LIB, LOC, Function(LIB, "tel", [Number(LIB, 1)]))))
        self.assertIsNone(pt._theory_name(TermSymbolic(LIB, LOC, Number(LIB, 1))))
        # theory atoms with arguments are not rewritten
        rules, _, _ = transform_program(":- &tel(1) { a }.")
        self.assertEqual(rules, ["#program initial(__t,__u).", " :- &tel(1) { a }."])

    def test_head(self):
        for prg in ("&tel { p([a]) }.", "&tel { p(a & b) }.", "&tel { (a<>b) }."):
            self.assertRaisesRegex(RuntimeError, "invalid", solve, prg)


def head_term(s: str):
    """
    Return the first term of the head theory atom of the given rule.
    """
    ret = []

    def extract(stm):
        if isinstance(stm, StatementRule):
            ret.append(stm.head.elements[0].tuple[0])

    parse_string(LIB, THEORY + s, extract)
    return ret[0]


class TestHelpers(unittest.TestCase):
    def test_str_location(self):
        def loc(a, b):
            return Location(Position(LIB, *a), Position(LIB, *b))

        self.assertEqual(tf.str_location(loc(("a", 1, 2), ("a", 1, 2))), "a:1:2")
        self.assertEqual(tf.str_location(loc(("a", 1, 2), ("a", 1, 3))), "a:1:2-3")
        self.assertEqual(tf.str_location(loc(("a", 1, 2), ("a", 2, 3))), "a:1:2-2:3")
        self.assertEqual(tf.str_location(loc(("a", 1, 2), ("b", 2, 3))), "a:1:2-b:2:3")

    def test_transformer(self):
        p = TermSymbolic(LIB, LOC, Function(LIB, "p", []))
        self.assertIs(tf.Transformer(LIB)(p), p)

    def test_interval(self):
        self.assertEqual(repr(th.Interval(1, 2)), "(1,2)")
        self.assertEqual(repr(th.IntervalSet([(1, 2)])), "IntervalSet([(1,2)])")

    def test_theory_term_to_term(self):
        def convert(s):
            return str(th.theory_term_to_term(LIB, head_term(f"&tel {{ {s} }}.")))

        self.assertEqual(convert("p(X,(a,b),-1,-a,1+2,a-b)"), "p(X,(a,b),-1,-a,3,a-b)")
        self.assertRaisesRegex(RuntimeError, "invalid term", convert, "[a]")
        self.assertRaisesRegex(RuntimeError, "invalid term", convert, "a & b")
        self.assertRaises(TypeError, th.theory_term_to_term, LIB, 1)

    def test_theory_term_to_atom(self):
        def convert(s):
            return str(th.theory_term_to_atom(LIB, head_term(f"&tel {{ {s} }}.")))

        self.assertEqual(convert("-p(1)"), "-p(1,__t)")
        self.assertRaisesRegex(RuntimeError, "invalid term", convert, "a & b")
        self.assertRaisesRegex(RuntimeError, "invalid", convert, "1")
        self.assertRaisesRegex(RuntimeError, "invalid", convert, "X")

    def test_add_range(self):
        x = TermVariable(LIB, LOC, "X")
        add = th.TheoryAtomTransformer(LIB, [])._add_range
        self.assertEqual(add(LOC, (1, 2), 0, 3), (1, 5))
        self.assertEqual(add(LOC, (1, float("inf")), 1, 1), (2, float("inf")))
        self.assertEqual(tuple(map(str, add(LOC, (1, 2), x, x))), ("X+1", "X+2"))
        self.assertEqual(tuple(map(str, add(LOC, (x, 2), 1, x))), ("1+X", "X+2"))


class TestTheoryHead(unittest.TestCase):
    def test_shifted(self):
        # shifted formulas only occur after shifting
        shifted = hd.TelShift(1, hd.TelAtom(True, "a", []))
        self.assertIs(hd.shift_formula(shifted, 1), shifted)
        self.assertRaises(TypeError, hd.head_formula_to_body_formula, shifted, lambda x: x)

    def test_str(self):
        a = hd.TelAtom(True, "a", [])
        self.assertEqual(str(hd.TelClause([a], True)), "a")
        self.assertEqual(str(hd.TelShift(0, a)), "(~(~a))")
        self.assertEqual(str(hd.TelShift(-1, a)), "(~(~(1<a)))")
        self.assertEqual(str(hd.TelShift(1, a)), "(~(~(1>a)))")
        self.assertEqual(repr(hd.HeadFormula(0, a, 1)), f"HeadFormula(0,{a!r})")
