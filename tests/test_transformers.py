import unittest
from typing import ClassVar

from clingo.ast import parse_string
from clingo.ast.statements import StatementComment, StatementRule, StatementShowSignature, StatementTheory
from clingo.core import Library

import telingo.transformers as tfs
from telingo.transformers import program as prg
from telingo.transformers import term as tt
from telingo.transformers import transformer as tf

LIB = Library()


def parse_term(t):
    ret = [None]

    def extract_term(s):
        if isinstance(s, StatementRule):
            ret[0] = s.head.literal.atom

    parse_string(LIB, f"{t}.", extract_term)
    return ret[0]


def transform_term(s, replace_future=False, fail_future=False, fail_past=False):
    a = set()
    m = [0]
    t = tt.TermTransformer(LIB, a)
    return str(t(parse_term(s), replace_future, fail_future, fail_past, m)), a, m[0]


class TestTermTransformer(unittest.TestCase):
    def test_keep_future(self):
        self.assertEqual(transform_term("p"), ("p(__t)", set(), 0))
        self.assertEqual(transform_term("p'p"), ("p'p(__t)", set(), 0))
        self.assertEqual(transform_term("'p"), ("p(__t+(-1))", set(), 0))
        self.assertEqual(transform_term("''p"), ("p(__t+(-2))", set(), 0))
        self.assertEqual(transform_term("p'"), ("p(__t+1)", set(), 1))
        self.assertEqual(transform_term("p''"), ("p(__t+2)", set(), 2))
        self.assertEqual(transform_term("'p''"), ("p(__t+1)", set(), 1))
        self.assertEqual(transform_term("''p'"), ("p(__t+(-1))", set(), 0))
        self.assertEqual(transform_term("''p'(X,Y)"), ("p(X,Y,__t+(-1))", set(), 0))

    def test_replace_future(self):
        self.assertEqual(transform_term("-p", True), ("-p(__t)", set(), 0))
        self.assertEqual(transform_term("p", True), ("p(__t)", set(), 0))
        self.assertEqual(transform_term("p'p", True), ("p'p(__t)", set(), 0))
        self.assertEqual(transform_term("'p", True), ("p(__t+(-1))", set(), 0))
        self.assertEqual(transform_term("''p", True), ("p(__t+(-2))", set(), 0))
        self.assertEqual(transform_term("p'", True), ("__future_p(1,__t+1)", {("p", 0, True, 1)}, 0))
        self.assertEqual(transform_term("p''", True), ("__future_p(2,__t+2)", {("p", 0, True, 2)}, 0))
        self.assertEqual(transform_term("'p''", True), ("__future_p(1,__t+1)", {("p", 0, True, 1)}, 0))
        self.assertEqual(transform_term("''p'", True), ("p(__t+(-1))", set(), 0))
        self.assertEqual(transform_term("p'(X,Y)", True), ("__future_p(X,Y,1,__t+1)", {("p", 2, True, 1)}, 0))
        self.assertEqual(transform_term("-p'(X,Y)", True), ("-__future_p(X,Y,1,__t+1)", {("p", 2, False, 1)}, 0))

    def test_fail(self):
        self.assertRaisesRegex(RuntimeError, "past atoms not supported", transform_term, "'p", fail_past=True)
        self.assertRaisesRegex(RuntimeError, "past atoms not supported", transform_term, "_p", fail_past=True)
        self.assertRaisesRegex(RuntimeError, "future atoms not supported", transform_term, "p'", fail_future=True)

    def test_pool(self):
        self.assertEqual(transform_term("p'(1;2,3)"), ("p(1,__t+1;2,3,__t+1)", set(), 1))


def parse_rule(r):
    ret = []
    parse_string(LIB, r, ret.append)
    return ret[-1]


def transform_program(p):
    a = set()
    c = {}
    r = []
    ret = []
    t = prg.ProgramTransformer(LIB, a, c, r)

    def append(s):
        s = t.transform(s)
        if s is not None:
            ret.append(str(s))

    parse_string(LIB, p, append)
    return (ret, a, {key: [(str(r), str(l)) for r, l in stms] for key, stms in c.items()})


class TestClassify(unittest.TestCase):
    def test_constraint(self):
        self.assertTrue(tf.is_constraint(parse_rule(":-p.")))
        self.assertTrue(tf.is_constraint(parse_rule("#false :- p.")))
        self.assertTrue(tf.is_constraint(parse_rule("not q :- p.")))
        self.assertTrue(tf.is_constraint(parse_rule("not not q :- p.")))
        self.assertFalse(tf.is_constraint(parse_rule("p.")))
        self.assertFalse(tf.is_constraint(parse_rule("{p}.")))
        self.assertFalse(tf.is_constraint(parse_rule("a | b.")))
        self.assertFalse(tf.is_constraint(parse_rule("not a:#true.")))

    def test_disjunction(self):
        self.assertTrue(tf.is_disjunction(parse_rule("a|b.")))
        self.assertTrue(tf.is_disjunction(parse_rule("a:#true.")))
        self.assertFalse(tf.is_disjunction(parse_rule("a.")))
        self.assertFalse(tf.is_disjunction(parse_rule(":-a.")))

    def test_normal(self):
        self.assertTrue(tf.is_normal(parse_rule("a.")))
        self.assertTrue(tf.is_normal(parse_rule("a :- b.")))
        self.assertFalse(tf.is_normal(parse_rule("a:#true.")))
        self.assertFalse(tf.is_normal(parse_rule("not a.")))
        self.assertFalse(tf.is_normal(parse_rule("{a}.")))


class TestProgramTransformer(unittest.TestCase):
    def test_rule(self):
        # simple rules
        self.assertEqual(transform_program("p."), (["#program initial(__t,__u).", "p(__t)."], set(), {}))
        self.assertEqual(
            transform_program("p :- 'p."), (["#program initial(__t,__u).", "p(__t) :- p(__t+(-1))."], set(), {})
        )
        self.assertEqual(
            transform_program("p'."),
            (["#program initial(__t,__u).", "__future_p(1,__t+1)."], {("p", 0, True, 1)}, {}),
        )
        self.assertRaisesRegex(RuntimeError, "past atoms not supported", transform_program, "'p.")
        self.assertRaisesRegex(RuntimeError, "future atoms not supported", transform_program, "p :- p'.")
        # body aggregates
        self.assertEqual(
            transform_program("p :- {'p:q}."),
            (["#program initial(__t,__u).", "p(__t) :- { p(__t+(-1)): q(__t) }."], set(), {}),
        )
        self.assertEqual(
            transform_program("p :- {p:'q}."),
            (["#program initial(__t,__u).", "p(__t) :- { p(__t): q(__t+(-1)) }."], set(), {}),
        )
        self.assertRaisesRegex(RuntimeError, "future atoms not supported", transform_program, "p :- {p : q'}.")
        self.assertRaisesRegex(RuntimeError, "future atoms not supported", transform_program, "p :- {p' : q}.")
        # head aggregates
        self.assertRaisesRegex(RuntimeError, "future atoms not supported", transform_program, "{p' : 'q}.")
        self.assertRaisesRegex(RuntimeError, "future atoms not supported", transform_program, "{not p' : 'q}.")
        self.assertEqual(
            transform_program("{not 'p : 'q}."),
            (["#program initial(__t,__u).", "{ not p(__t+(-1)): q(__t+(-1)) }."], set(), {}),
        )
        self.assertRaisesRegex(RuntimeError, "past atoms not supported", transform_program, "{'p : q}.")
        self.assertRaisesRegex(RuntimeError, "future atoms not supported", transform_program, "{p : q'}.")
        # head aggregates
        self.assertRaisesRegex(RuntimeError, "future atoms not supported", transform_program, "p'|q.")
        # initial, final, true, and false
        self.assertEqual(
            transform_program("&initial."), (["#program initial(__t,__u).", "not not __initial(__t)."], set(), {})
        )
        self.assertEqual(
            transform_program("&final."), (["#program initial(__t,__u).", "not not __final(__t)."], set(), {})
        )
        self.assertEqual(transform_program("&true."), (["#program initial(__t,__u).", "not not #true."], set(), {}))
        self.assertEqual(transform_program("&false."), (["#program initial(__t,__u).", " :- ."], set(), {}))

    def test_constraint(self):
        # simple rules
        self.assertEqual(transform_program(":- p."), (["#program initial(__t,__u).", " :- p(__t)."], set(), {}))
        self.assertEqual(transform_program(":- 'p."), (["#program initial(__t,__u).", " :- p(__t+(-1))."], set(), {}))
        self.assertEqual(transform_program(":- _p."), (["#program initial(__t,__u).", " :- p(0)."], set(), {}))
        self.assertEqual(
            transform_program(":- p'."),
            (
                ["#program initial(__t,__u)."],
                set(),
                {("initial", 1): [(" :- p(__t+1); __final(__u).", " :- p(__t+1).")]},
            ),
        )
        self.assertEqual(
            transform_program("not p :- p'."),
            (
                ["#program initial(__t,__u)."],
                set(),
                {("initial", 1): [("not p(__t) :- p(__t+1); __final(__u).", "not p(__t) :- p(__t+1).")]},
            ),
        )
        self.assertEqual(
            transform_program("not 'p :- p'."),
            (
                ["#program initial(__t,__u)."],
                set(),
                {("initial", 1): [("not p(__t+(-1)) :- p(__t+1); __final(__u).", "not p(__t+(-1)) :- p(__t+1).")]},
            ),
        )
        self.assertEqual(
            transform_program("not p' :- p'."),
            (
                ["#program initial(__t,__u)."],
                set(),
                {("initial", 1): [("not p(__t+1) :- p(__t+1); __final(__u).", "not p(__t+1) :- p(__t+1).")]},
            ),
        )
        # body aggregates
        self.assertEqual(
            transform_program(":- {p':q'}."),
            (
                ["#program initial(__t,__u)."],
                set(),
                {("initial", 1): [(" :- { p(__t+1): q(__t+1) }; __final(__u).", " :- { p(__t+1): q(__t+1) }.")]},
            ),
        )
        # initial, final, true, and false
        self.assertEqual(
            transform_program(":-&initial."), (["#program initial(__t,__u).", " :- __initial(__t)."], set(), {})
        )
        self.assertEqual(
            transform_program(":-&final."), (["#program initial(__t,__u).", " :- __final(__t)."], set(), {})
        )
        self.assertEqual(transform_program(":-&true."), (["#program initial(__t,__u).", " :- #true."], set(), {}))
        self.assertEqual(transform_program(":-&false."), (["#program initial(__t,__u).", " :- #false."], set(), {}))

    def test_theory(self):
        self.assertEqual(
            transform_program(":- &tel { a }."), (["#program initial(__t,__u).", " :- &tel(__t) { a }."], set(), {})
        )
        self.assertEqual(
            transform_program("a :- not &tel { a }."),
            (["#program initial(__t,__u).", "a(__t) :- not &tel(__t) { a }."], set(), {}),
        )
        self.assertEqual(
            transform_program("a :- not not &tel { a }."),
            (["#program initial(__t,__u).", "a(__t) :- not not &tel(__t) { a }."], set(), {}),
        )
        self.assertRaisesRegex(RuntimeError, "temporal formulas not supported", transform_program, "a :- &tel { a }.")
        self.assertRaisesRegex(
            RuntimeError, "invalid operator in temporal formula", transform_program, "&tel { a -> b } :- a."
        )
        self.assertRaisesRegex(RuntimeError, "invalid temporal formula", transform_program, ":- &tel { a, a }.")
        self.assertRaisesRegex(RuntimeError, "invalid temporal formula", transform_program, ":- &tel { a; a, b }.")

    def test_operators(self):
        self.assertEqual(transform_program("-p."), (["#program initial(__t,__u).", "-p(__t)."], set(), {}))
        self.assertEqual(
            transform_program("-p'."),
            (["#program initial(__t,__u).", "-__future_p(1,__t+1)."], {("p", 0, False, 1)}, {}),
        )
        self.assertRaisesRegex(RuntimeError, "initially operator cannot be used with primes", transform_program, "_p'.")
        self.assertRaisesRegex(RuntimeError, "finally operator not yet supported", transform_program, "p_.")
        self.assertRaisesRegex(
            RuntimeError, "finally and initially operator cannot used together", transform_program, "_p_."
        )
        self.assertRaisesRegex(RuntimeError, "past atoms not supported", transform_program, "_p :- q.")
        self.assertRaisesRegex(RuntimeError, "dynamic formulas not supported", transform_program, "&del{a}.")
        self.assertRaisesRegex(
            RuntimeError, "invalid temporal formula in rule head", transform_program, "&tel{>a} | b."
        )
        self.assertEqual(
            transform_program(":- &del{a}."), (["#program initial(__t,__u).", " :- &del(__t) { a }."], set(), {})
        )
        self.assertEqual(
            transform_program(":- not &foo{a}."), (["#program initial(__t,__u).", " :- not &foo { a }."], set(), {})
        )

    def test_statements(self):
        initial = "#program initial(__t,__u)."
        self.assertEqual(transform_program("#external p. [true]"), ([initial, "#external p(__t). [true]"], set(), {}))
        self.assertRaisesRegex(RuntimeError, "future atoms not supported", transform_program, "#external p' : q.")
        self.assertEqual(transform_program("#project p : q."), ([initial, "#project p(__t): q(__t)."], set(), {}))
        self.assertEqual(
            transform_program("#heuristic p : 'q. [1,sign]"),
            ([initial, "#heuristic p(__t): q(__t+(-1)). [1,sign]"], set(), {}),
        )
        self.assertEqual(
            transform_program("#minimize { 1,X : p(X), 'q }."),
            ([initial, "#minimize { 1,X: p(X,__t), q(__t+(-1)) }."], set(), {}),
        )
        self.assertEqual(transform_program(":~ p. [1]"), ([initial, " :~ p(__t). [1]"], set(), {}))
        self.assertEqual(transform_program("#show X : p(X)."), ([initial, "#show X: p(X,__t)."], set(), {}))
        self.assertEqual(transform_program("#edge (1,2) : p."), ([initial, "#edge (1,2): p(__t)."], set(), {}))
        self.assertEqual(transform_program("p : q."), ([initial, "p(__t): q(__t)."], set(), {}))
        self.assertEqual(transform_program("p :- q : 'r."), ([initial, "p(__t) :- q(__t): r(__t+(-1))."], set(), {}))
        # signatures get an additional time parameter
        self.assertEqual(transform_program("#show p/1."), (["#show p/2."], set(), {}))
        self.assertEqual(transform_program("#show -p/1."), (["#show -p/2."], set(), {}))
        self.assertEqual(transform_program("#project p/1."), (["#project p/2."], set(), {}))
        self.assertEqual(transform_program("#defined p/1."), (["#defined p/2."], set(), {}))
        # program parts
        self.assertEqual(
            transform_program("#program foo(k). p(k)."), (["#program foo(k,__t,__u).", "p(k,__t)."], set(), {})
        )
        self.assertEqual(
            transform_program("#program final. :- p. #minimize {1:q}. #show X : p(X)."),
            (
                [
                    "#program always(__t,__u).",
                    " :- p(__t); __final(__t).",
                    "#minimize { 1: q(__t), __final(__t) }.",
                    "#show X: p(X,__t); __final(__t).",
                ],
                set(),
                {},
            ),
        )


def is_hide(s):
    return isinstance(s, StatementShowSignature) and not s.value


def hidden(p):
    r = []

    def append(s):
        if is_hide(s):
            r.append(str(s))

    tfs.transform(LIB, [p], append)
    return r


def transform(p):
    r = []

    def append(s):
        if not isinstance(s, (StatementTheory, StatementComment)) and not is_hide(s):
            r.append(str(s).replace(". [false]", "."))

    f, c = tfs.transform(LIB, [p], append)
    return r, f, c


class TestTransform(unittest.TestCase):
    static: ClassVar = [
        "#program initial(__t,__u).",
        "__initial(__t).",
        "#program always(__t,__u).",
        "#external __final(__t).",
    ]
    parts: ClassVar = [
        ("always", "always", range(1)),
        ("dynamic", "dynamic", range(1)),
        ("initial", "initial", range(1)),
    ]

    def test_transform(self):
        self.maxDiff = None
        self.assertEqual(
            transform("p."), (["#program initial(__t,__u).", "p(__t)."] + TestTransform.static, [], TestTransform.parts)
        )
        self.assertEqual(
            transform("p'."),
            (
                [
                    "#program initial(__t,__u).",
                    "__future_p(1,__t+1).",
                    "#program always(__t,__u).",
                    "p(__t) :- __future_p(1,__t).",
                ]
                + TestTransform.static,
                [("__future_p", 2, True)],
                TestTransform.parts,
            ),
        )
        self.assertEqual(
            transform("p(X)|q."),
            (["#program initial(__t,__u).", "p(X,__t); q(__t)."] + TestTransform.static, [], TestTransform.parts),
        )
        self.assertEqual(
            transform(":- p''."),
            (
                [
                    "#program initial(__t,__u).",
                    "#program initial_0_1(__t,__u).",
                    " :- p(__t+2); __final(__u).",
                    "#program initial_2(__t,__u).",
                    " :- p(__t+2).",
                ]
                + TestTransform.static,
                [],
                [("initial", "initial_0_1", range(2)), ("initial", "initial_2", range(2, 3))] + TestTransform.parts,
            ),
        )

    def test_hidden(self):
        base = ["#show __final/1. [false]", "#show __initial/1. [false]"]
        self.assertEqual(hidden("p."), base)
        self.assertEqual(
            hidden("p'."), ["#show __final/1. [false]", "#show __future_p/2. [false]", "#show __initial/1. [false]"]
        )
        self.assertEqual(
            hidden("-p'(X) :- q(X)."),
            ["#show __final/1. [false]", "#show -__future_p/3. [false]", "#show __initial/1. [false]"],
        )
        self.assertEqual(
            hidden("&tel { > a } :- b."),
            [
                "#show __aux_0/1. [false]",
                "#show __false/1. [false]",
                "#show __final/1. [false]",
                "#show __initial/1. [false]",
            ],
        )
