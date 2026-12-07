import os
import subprocess
import sys
import tempfile
import unittest

import telingo

SAT, UNSAT, EXHAUSTED, ERROR = 10, 20, 30, 65


def run(prg, *args, files=()):
    """
    Run the telingo application on the given program passed via stdin.

    Returns the exit code and the output.
    """
    proc = subprocess.run([sys.executable, "-m", "telingo", "-V0", *args, *files], input=prg,
                          capture_output=True, text=True, timeout=60, check=False)
    return proc.returncode, proc.stdout + proc.stderr


class TestApp(unittest.TestCase):

    def test_states(self):
        code, out = run("p. q'. #program always. r. #program dynamic. s :- 'p.")
        self.assertEqual(code, SAT)
        self.assertEqual(out.splitlines(), [
            " State 0:", "  p", "  r",
            " State 1:", "  q", "  r", "  s",
            "SATISFIABLE"])
        self.assertNotIn("__", out)

    def test_empty_intermediate_state(self):
        code, out = run("p. #program dynamic. q :- ''p. #program final. :- not q.")
        self.assertEqual(code, SAT)
        self.assertEqual(out.splitlines(), [" State 0:", "  p", " State 1:", " State 2:", "  q", "SATISFIABLE"])

    def test_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            a, b = os.path.join(tmp, "a.lp"), os.path.join(tmp, "b.lp")
            with open(a, "w", encoding="utf-8") as f:
                f.write("p(X) :- d(X).\n")
            with open(b, "w", encoding="utf-8") as f:
                f.write("d(1).\n")
            code, out = run("", files=(a, b))
            self.assertEqual(code, SAT)
            self.assertIn("  d(1)\n  p(1)", out)
            code, out = run("d(2).", files=(a, "-"))
            self.assertEqual(code, SAT)
            self.assertIn("  d(2)\n  p(2)", out)

    def test_options(self):
        self.assertEqual(run("#program always. :- &final.", "--tmax=3")[0], UNSAT)
        code, out = run("p.", "--tmin=3", "0")
        self.assertEqual(code, EXHAUSTED)
        self.assertEqual(out.count("SATISFIABLE"), 1)
        # the last solve call determines the exit code
        code, out = run("#program dynamic. :- 'p. #program initial. p.", "--tstop=unsat", "--tmax=5", "0")
        self.assertEqual(code, UNSAT)
        self.assertEqual(out.count("State 0"), 1)
        for opt in ("--tmin=-1", "--tmin=x", "--tmax=-1", "--tstop=foo"):
            code, out = run("p.", opt)
            self.assertEqual(code, ERROR, opt)
            self.assertIn("invalid value", out)

    def test_version(self):
        code, out = run("", "--version")
        self.assertEqual(code, 0)
        self.assertIn(f"telingo version {telingo.__version__}", out)

    def test_error(self):
        code, out = run("p :- p'.")
        self.assertNotIn(code, (SAT, UNSAT, EXHAUSTED))
        self.assertIn("future atoms not supported", out)
