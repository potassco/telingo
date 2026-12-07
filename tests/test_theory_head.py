from clingo.ast import Program
from clingo.control import Control
from clingo.core import Library
from clingo.symbol import Number

from telingo import transformers as tf
from telingo.theory import head as hd


def theory_atoms(s):
    lib = Library()
    ctl = Control(lib)
    prg = Program(lib)
    tf.transform(lib, [s], prg.add)
    ctl.join(prg)
    zero = Number(lib, 0)
    ctl.ground([("initial", [zero, zero]), ("always", [zero, zero])])
    return sorted(str(hd.translate_formula(lib, x, lambda y: y)) for x in ctl.base.theory)


class TestTheoryHead:
    def test_transform(self):
        assert theory_atoms("&tel { >a }.") == ["(1>a)@0"]
        assert theory_atoms("&tel { > >a }.") == ["(1>(1>a))@0"]
        assert theory_atoms("&tel { >>a }.") == ["(>*((~__final)|a))@0"]
        assert theory_atoms("&tel { a>?b }.") == ["(a>?b)@0"]
        assert theory_atoms("&tel { a>*b }.") == ["(a>*b)@0"]
        assert theory_atoms("&tel { -a }.") == ["-a@0"]
        assert theory_atoms("&tel { ~a }.") == ["(~a)@0"]
        assert theory_atoms("&tel { a&b }.") == ["(a&b)@0"]
        assert theory_atoms("&tel { a|b }.") == ["(a|b)@0"]
        assert theory_atoms("&tel { &final }.") == ["(~(~__final))@0"]
        assert theory_atoms("&tel { &true }.") == ["&true@0"]
        assert theory_atoms("&tel { &false }.") == ["&false@0"]
        assert theory_atoms("&tel { &initial }.") == ["(~(~__initial))@0"]
        assert theory_atoms("&tel { a;b }.") == ["(a|b)@0"]
