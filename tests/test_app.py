import subprocess
import sys

import telingo

SAT, UNSAT, EXHAUSTED, ERROR = 10, 20, 30, 65


def run(prg, *args, files=()):
    """
    Run the telingo application on the given program passed via stdin.

    Returns the exit code and the output.
    """
    proc = subprocess.run(
        [sys.executable, "-m", "telingo", "-V0", *args, *files],
        input=prg,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    return proc.returncode, proc.stdout + proc.stderr


class TestApp:
    def test_states(self):
        code, out = run("p. q'. #program always. r. #program dynamic. s :- 'p.")
        assert code == SAT
        assert out.splitlines() == [" State 0:", "  p", "  r", " State 1:", "  q", "  r", "  s", "SATISFIABLE"]
        assert "__" not in out

    def test_empty_intermediate_state(self):
        code, out = run("p. #program dynamic. q :- ''p. #program final. :- not q.")
        assert code == SAT
        assert out.splitlines() == [" State 0:", "  p", " State 1:", " State 2:", "  q", "SATISFIABLE"]

    def test_files(self, tmp_path):
        a, b = tmp_path / "a.lp", tmp_path / "b.lp"
        a.write_text("p(X) :- d(X).\n", "utf-8")
        b.write_text("d(1).\n", "utf-8")
        code, out = run("", files=(a, b))
        assert code == SAT
        assert "  d(1)\n  p(1)" in out
        code, out = run("d(2).", files=(a, "-"))
        assert code == SAT
        assert "  d(2)\n  p(2)" in out

    def test_options(self):
        assert run("#program always. :- &final.", "--tmax=3")[0] == UNSAT
        code, out = run("p.", "--tmin=3", "0")
        assert code == EXHAUSTED
        assert out.count("SATISFIABLE") == 1
        # the last solve call determines the exit code
        code, out = run("#program dynamic. :- 'p. #program initial. p.", "--tstop=unsat", "--tmax=5", "0")
        assert code == UNSAT
        assert out.count("State 0") == 1
        for opt in ("--tmin=-1", "--tmin=x", "--tmax=-1", "--tstop=foo"):
            code, out = run("p.", opt)
            assert code == ERROR, opt
            assert "invalid value" in out

    def test_version(self):
        code, out = run("", "--version")
        assert code == 0
        assert f"telingo version {telingo.__version__}" in out

    def test_error(self):
        code, out = run("p :- p'.")
        assert code not in (SAT, UNSAT, EXHAUSTED)
        assert "future atoms not supported" in out
