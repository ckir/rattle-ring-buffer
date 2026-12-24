#!/usr/bin/env python3
"""Tests of the break-it check's own logic. They need no compiler.

Run them from anywhere: python3 tools/test_break_it.py
"""
import contextlib
import io
import os
import pathlib
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import break_it  # noqa: E402

PUSH_ERROR = "error: `impl-Ring-push` has goals that its tactic doesn't prove"
MAIN_ERROR = "error: `main` has goals that its tactic doesn't prove"
TWO_FUNCTIONS = "\n".join([
    PUSH_ERROR,
    "  --> src/main.rt:40:5",
    "   |",
    "40 |     pub fn push(&mut self, value: u32) -> bool",
    "   |     ^",
    "    goal returns-clause-room, line 46 : ⟦self.old < 8 → ..⟧",
    "      -- change the statement",
    MAIN_ERROR,
    "    goal returns, line 90 : ⟦result ≡ 12⟧",
    "",
    "found 1 error",
])


REAL_REFUSAL = (pathlib.Path(__file__).resolve().parent / "real_refusal.txt").read_text()


class RealOutput(unittest.TestCase):
    """tools/real_refusal.txt is what a build printed for the bug 'push on a full buffer returns true'."""

    def test_its_goal_is_found_under_its_function(self):
        self.assertEqual(break_it.open_goals(REAL_REFUSAL), {"impl-Ring-push": ["returns-then-len-eq8-clause-full"]})

    def test_it_counts_as_a_refusal_only_for_that_clause(self):
        self.assertEqual(break_it.verdict(1, REAL_REFUSAL, ("impl-Ring-push", "clause-full")), ("REFUSED", True))
        self.assertEqual(break_it.verdict(1, REAL_REFUSAL, ("impl-Ring-push", "clause-room")), ("WRONG REASON", False))
        self.assertEqual(break_it.verdict(1, REAL_REFUSAL, ("impl-Ring-pop", "clause-full")), ("WRONG REASON", False))


class OpenGoals(unittest.TestCase):
    def test_goals_are_listed_under_their_own_function(self):
        self.assertEqual(break_it.open_goals(TWO_FUNCTIONS),
                         {"impl-Ring-push": ["returns-clause-room"], "main": ["returns"]})

    def test_another_kind_of_error_ends_the_function(self):
        output = "\n".join([PUSH_ERROR, "error: expected an expression", "    goal returns, line 3 : x"])
        self.assertEqual(break_it.open_goals(output), {"impl-Ring-push": []})

    def test_a_line_that_is_not_indented_ends_the_function(self):
        for ender in ("found 1 error", "ERROR: Build did NOT complete successfully", "Target //:ring failed to build"):
            output = "\n".join([PUSH_ERROR, ender, "    goal returns, line 3 : x"])
            self.assertEqual(break_it.open_goals(output), {"impl-Ring-push": []}, ender)

    def test_only_a_line_of_the_goal_shape_counts(self):
        output = "\n".join([
            PUSH_ERROR,
            "    goal returns-clause-full, line 45 : ⟦..⟧",
            "    goal of the proof is unclear",
            "      from Rattle.ring.crate.needs use goal",
            "    given loop-x : goal returns, line 1 : x",
        ])
        self.assertEqual(break_it.open_goals(output), {"impl-Ring-push": ["returns-clause-full"]})

    def test_goals_that_proofs_do_not_answer_count_too(self):
        output = "error: `impl-Ring-len` has goals that proofs/ doesn't answer\n    goal loop-smaller, line 35 : x"
        self.assertEqual(break_it.open_goals(output), {"impl-Ring-len": ["loop-smaller"]})

    def test_no_error_gives_nothing(self):
        self.assertEqual(break_it.open_goals("INFO: Build completed successfully"), {})


class Verdict(unittest.TestCase):
    def test_refused_for_the_named_goal_of_the_named_function(self):
        self.assertEqual(break_it.verdict(1, TWO_FUNCTIONS, ("impl-Ring-push", "returns-clause-room")), ("REFUSED", True))
        self.assertEqual(break_it.verdict(1, TWO_FUNCTIONS, ("impl-Ring-push", "clause-room")), ("REFUSED", True))

    def test_a_goal_of_another_function_does_not_count(self):
        self.assertEqual(break_it.verdict(1, TWO_FUNCTIONS, ("impl-Ring-push", "returns")), ("WRONG REASON", False))
        self.assertEqual(break_it.verdict(1, TWO_FUNCTIONS, ("main", "clause-room")), ("WRONG REASON", False))

    def test_a_longer_goal_name_does_not_count(self):
        output = PUSH_ERROR + "\n    goal returns-clause-roomy, line 1 : x\n    goal xclause-room, line 2 : y"
        self.assertEqual(break_it.verdict(1, output, ("impl-Ring-push", "clause-room")), ("WRONG REASON", False))

    def test_a_failure_with_no_open_goal_does_not_count(self):
        for output in ("error: expected an expression\n --> src/main.rt:72:29", "", "bazel: command not found"):
            self.assertEqual(break_it.verdict(1, output, ("sum", "loop-x-init")), ("WRONG REASON", False))
        self.assertEqual(break_it.verdict(127, "No such file", ("sum", "loop-x-init")), ("WRONG REASON", False))

    def test_a_build_that_passes_is_accepted(self):
        self.assertEqual(break_it.verdict(0, "", ("main", "returns")), ("ACCEPTED", False))
        self.assertEqual(break_it.verdict(0, TWO_FUNCTIONS, ("main", "returns")), ("ACCEPTED", False))

    def test_a_known_limit_has_to_be_accepted(self):
        self.assertEqual(break_it.verdict(0, "", break_it.ACCEPT), ("ACCEPTED", True))
        self.assertEqual(break_it.verdict(1, TWO_FUNCTIONS, break_it.ACCEPT), ("REFUSED", False))


class Table(unittest.TestCase):
    def test_every_bug_changes_the_source_exactly_once(self):
        good = break_it.SOURCE.read_text()
        for name, old, new, _ in break_it.BUGS:
            self.assertNotEqual(old, new, name)
            self.assertEqual(good.count(old), 1, name)

    def test_names_are_distinct_and_both_kinds_are_present(self):
        names = [bug[0] for bug in break_it.BUGS]
        self.assertEqual(len(names), len(set(names)))
        self.assertTrue(any(bug[3] is break_it.ACCEPT for bug in break_it.BUGS))
        self.assertTrue(any(bug[3] is not break_it.ACCEPT for bug in break_it.BUGS))

    def test_the_source_is_total_throughout(self):
        self.assertEqual(break_it.totality_problems(break_it.SOURCE.read_text()), [])


class Totality(unittest.TestCase):
    GOOD = '#![targets("x86_64-linux")]\n#![total]\n\nfn a() {}\n'

    def test_the_crate_mark_alone_is_enough(self):
        self.assertEqual(break_it.totality_problems(self.GOOD), [])

    def test_a_missing_or_narrower_crate_mark_is_found(self):
        for text in ("fn a() {}\n", "#[total]\nfn a() {}\n", "// #![total]\nfn a() {}\n", "#![never_panics]\nfn a() {}\n"):
            self.assertEqual(break_it.totality_problems(text), ["it has no line `#![total]`"], text)
        self.assertEqual(break_it.totality_problems("#![total(derives)]\nfn a() {}\n"),
                         ["it has no line `#![total]`", "it uses `#![total(`"])

    def test_each_way_to_opt_out_is_found(self):
        for word in ("#[partial]", "total_if", "panics_only_if", "#[unconfined]"):
            for text in (f"{word}\nfn b() {{}}\n", f"fn b()\n    {word} {{ x }}\n{{}}\n", f"{word} fn b() {{}}\n"):
                self.assertEqual(break_it.totality_problems(self.GOOD + text), [f"it uses `{word}`"], text)

    def test_a_comment_that_names_one_does_not_count(self):
        for comment in ("// no #[partial] here\n/// nor total_if\n", "/* total_if is not needed */\n",
                        "/*\n#[unconfined]\n*/\n", "fn a() {} /* spec { x } */ // #[partial]\n"):
            self.assertEqual(break_it.totality_problems(self.GOOD + comment), [], comment)

    def test_a_crate_mark_inside_a_block_comment_does_not_count(self):
        self.assertEqual(break_it.totality_problems("/*\n#![total]\n*/\nfn a() {}\n"), ["it has no line `#![total]`"])

    def test_spaces_inside_a_mark_do_not_hide_it(self):
        self.assertEqual(break_it.totality_problems(self.GOOD + "#[ partial ]\nfn b() {}\n"), ["it uses `#[partial]`"])
        self.assertEqual(break_it.totality_problems(self.GOOD + "# [unconfined]\nfn b() {}\n"), ["it uses `#[unconfined]`"])
        self.assertEqual(break_it.totality_problems("#! [ total ]\nfn a() {}\n"), [])
        self.assertEqual(break_it.totality_problems("#![total (derives)]\nfn a() {}\n"),
                         ["it has no line `#![total]`", "it uses `#![total(`"])

    def test_a_spec_clause_is_found_and_the_specs_module_is_not(self):
        text = self.GOOD + "fn b()\n    spec { λ run. partial (λ _. any_effects) requires run ensures }\n{}\n"
        self.assertEqual(break_it.totality_problems(text), ["it uses `spec{`"])
        self.assertEqual(break_it.totality_problems(self.GOOD + "    ensures { result ≡ specs.sum items.now }\n"), [])

    def test_every_function_of_the_program_has_entries_for_both_halves_of_total(self):
        functions = {"impl-Ring-new", "impl-Ring-len", "impl-Ring-push", "impl-Ring-pop", "sum", "main"}

        def guarded(goal):
            return {expected[0] for _, _, _, expected in break_it.BUGS if expected and expected[1] == goal}
        self.assertEqual(guarded("panic!abort-allowed"), functions)
        self.assertEqual(guarded("loop-smaller"), functions - {"sum"})


class Run(unittest.TestCase):
    """run() with a build that is faked, on a copy of a small source file."""

    GOOD = "let a = 1;\nlet b = 2;\n"
    BUGS = [("first", "a = 1", "a = 9", ("f", "returns")), ("limit", "b = 2", "b = 8", break_it.ACCEPT)]
    REFUSAL = "error: `f` has goals that its tactic doesn't prove\n    goal returns, line 1 : x"

    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.source = pathlib.Path(self.folder.name) / "main.rt"
        self.source.write_text(self.GOOD)
        self.seen = []

    def tearDown(self):
        self.folder.cleanup()

    def build(self, answers):
        def fake():
            text = self.source.read_text()
            self.seen.append(text)
            return answers(text)
        return fake

    def honest(self, text):
        return (1, self.REFUSAL) if "a = 9" in text else (0, "")

    def test_all_as_expected(self):
        wrong, rebuilt = break_it.run(self.source, self.BUGS, self.build(self.honest), print_to=None)
        self.assertEqual((wrong, rebuilt), (0, True))
        self.assertEqual(self.seen, ["let a = 9;\nlet b = 2;\n", "let a = 1;\nlet b = 8;\n", self.GOOD])
        self.assertEqual(self.source.read_text(), self.GOOD)

    def test_a_bug_that_is_accepted_is_counted(self):
        wrong, rebuilt = break_it.run(self.source, self.BUGS, self.build(lambda text: (0, "")), print_to=None)
        self.assertEqual((wrong, rebuilt), (1, True))

    def test_a_known_limit_that_is_refused_is_counted(self):
        def answers(text):
            return (0, "") if text == self.GOOD else (1, self.REFUSAL)
        wrong, rebuilt = break_it.run(self.source, self.BUGS, self.build(answers), print_to=None)
        self.assertEqual((wrong, rebuilt), (1, True))

    def test_the_last_build_is_of_the_unchanged_source_and_its_failure_is_reported(self):
        def answers(text):
            return (1, "broken") if text == self.GOOD else self.honest(text)
        wrong, rebuilt = break_it.run(self.source, self.BUGS, self.build(answers), print_to=None)
        self.assertEqual(self.seen[-1], self.GOOD)
        self.assertEqual((wrong, rebuilt), (0, False))

    def test_an_interrupt_restores_the_source_and_builds_it_again(self):
        def answers(text):
            if "b = 8" in text:
                raise KeyboardInterrupt
            return self.honest(text)
        with self.assertRaises(KeyboardInterrupt):
            break_it.run(self.source, self.BUGS, self.build(answers), print_to=None)
        self.assertEqual(self.source.read_text(), self.GOOD)
        self.assertEqual(self.seen[-1], self.GOOD)

    def test_a_bug_whose_text_is_missing_stops_before_anything_is_changed(self):
        with self.assertRaises(SystemExit):
            break_it.run(self.source, [("gone", "c = 3", "c = 4", break_it.ACCEPT)], self.build(self.honest), print_to=None)
        self.assertEqual(self.seen, [])
        self.assertEqual(self.source.read_text(), self.GOOD)


class Build(unittest.TestCase):
    def test_it_builds_the_program_in_the_project_and_returns_all_its_output(self):
        done = mock.Mock(returncode=3, stdout="out;", stderr="err")
        with mock.patch.object(break_it.subprocess, "run", return_value=done) as ran:
            self.assertEqual(break_it.build(), (3, "out;err"))
        self.assertEqual(ran.call_args.args[0], ["bazel", "build", "//:ring"])
        self.assertEqual(ran.call_args.kwargs["cwd"], break_it.ROOT)

    def test_a_missing_bazel_is_a_failed_build(self):
        with mock.patch.object(break_it.subprocess, "run", side_effect=FileNotFoundError("no bazel")):
            self.assertEqual(break_it.build(), (127, "no bazel"))


class Main(unittest.TestCase):
    """main() with run() faked: what it checks first, and its exit status."""

    def setUp(self):
        self.handlers = {signum: signal.getsignal(signum) for signum in break_it.SIGNALS}

    def tearDown(self):
        for signum, handler in self.handlers.items():
            signal.signal(signum, handler)

    def status(self, result, source_text=None):
        """The status main() exits with, what it printed, and how often it called run()."""
        with tempfile.TemporaryDirectory() as folder:
            source = break_it.SOURCE
            if source_text is not None:
                source = pathlib.Path(folder) / "main.rt"
                source.write_text(source_text)
            printed = io.StringIO()
            with mock.patch.object(break_it, "run", return_value=result) as ran, \
                    mock.patch.object(break_it, "SOURCE", source), contextlib.redirect_stdout(printed):
                with self.assertRaises(SystemExit) as exit_:
                    break_it.main()
        return exit_.exception.code, printed.getvalue(), ran.call_count

    def test_all_as_expected_exits_with_0(self):
        code, printed, calls = self.status((0, True))
        self.assertEqual((code, calls), (0, 1))
        self.assertIn(f"{len(break_it.BUGS)} of {len(break_it.BUGS)} as expected", printed)

    def test_an_unexpected_result_exits_with_1(self):
        code, printed, _ = self.status((2, True))
        self.assertEqual(code, 1)
        self.assertIn(f"{len(break_it.BUGS) - 2} of {len(break_it.BUGS)} as expected", printed)

    def test_a_failed_last_build_exits_with_1_and_claims_nothing(self):
        code, printed, _ = self.status((0, False))
        self.assertEqual((code, printed), (1, ""))

    def test_a_source_that_is_not_total_throughout_stops_it_before_any_build(self):
        code, _, calls = self.status((0, True), "#![total]\nfn a() {}\n#[partial]\nfn b() {}\n")
        self.assertEqual(calls, 0)
        self.assertIn("not total throughout: it uses `#[partial]`", code)

    def test_it_catches_the_three_signals(self):
        self.status((0, True))
        for signum in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            self.assertIs(signal.getsignal(signum), break_it.stop, signum)
        with self.assertRaises(KeyboardInterrupt):
            break_it.stop(signal.SIGTERM, None)


FAKE_BAZEL = """#!{python}
import pathlib, sys, time
root = pathlib.Path({root!r})
good = (root / "good.rt").read_text() == (root / "src" / "main.rt").read_text()
hang = (root / "hang").exists()  # read before the log is written: the test removes it once it sees the line
with open(root / "log", "a") as log:
    log.write("good\\n" if good else "changed\\n")
if hang:
    time.sleep(20)
sys.exit(0 if good else 1)
"""


class WholeScript(unittest.TestCase):
    """The script as a process, on a copy of the project, with a fake bazel on PATH."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = pathlib.Path(folder.name).resolve()
        for name in ("tools", "src", "bin", "empty"):
            (self.root / name).mkdir()
        shutil.copy(break_it.ROOT / "tools" / "break_it.py", self.root / "tools")
        self.good = break_it.SOURCE.read_text()
        (self.root / "src" / "main.rt").write_text(self.good)
        (self.root / "good.rt").write_text(self.good)
        bazel = self.root / "bin" / "bazel"
        bazel.write_text(FAKE_BAZEL.format(python=sys.executable, root=str(self.root)))
        bazel.chmod(0o755)

    def start(self, path):
        process = subprocess.Popen([sys.executable, str(self.root / "tools" / "break_it.py")],
                                   env={"PATH": str(self.root / path), "PYTHONDONTWRITEBYTECODE": "1"},
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.addCleanup(process.wait)
        self.addCleanup(process.kill)
        return process

    def builds(self):
        log = self.root / "log"
        return log.read_text().split() if log.exists() else []

    def wait_for_builds(self, count):
        deadline = time.monotonic() + 15
        while len(self.builds()) < count:
            self.assertLess(time.monotonic(), deadline, f"build {count} never started")
            time.sleep(0.02)

    def source(self):
        return (self.root / "src" / "main.rt").read_text()

    def test_each_signal_restores_the_source_and_builds_it_again(self):
        for signum in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            with self.subTest(signal=signum):
                (self.root / "log").unlink(missing_ok=True)
                (self.root / "hang").write_text("")
                process = self.start("bin")
                self.wait_for_builds(1)
                self.assertNotEqual(self.source(), self.good)
                (self.root / "hang").unlink()
                process.send_signal(signum)
                _, errors = process.communicate(timeout=15)
                self.assertEqual(process.returncode, 130)
                self.assertEqual(self.source(), self.good)
                self.assertEqual(self.builds(), ["changed", "good"])
                self.assertIn("break_it: interrupted", errors)
                self.assertNotIn("was not built again", errors)

    def test_a_second_signal_during_the_last_build_is_reported(self):
        (self.root / "hang").write_text("")
        process = self.start("bin")
        self.wait_for_builds(1)
        process.send_signal(signal.SIGTERM)
        self.wait_for_builds(2)
        process.send_signal(signal.SIGTERM)
        _, errors = process.communicate(timeout=15)
        self.assertEqual(process.returncode, 130)
        self.assertEqual(self.source(), self.good)
        self.assertEqual(self.builds(), ["changed", "good"])
        self.assertIn("was not built again", errors)

    def test_a_build_that_always_passes_fails_the_check(self):
        (self.root / "bin" / "bazel").write_text(f"#!{sys.executable}\n")
        output, _ = (process := self.start("bin")).communicate(timeout=30)
        self.assertEqual(process.returncode, 1)
        self.assertIn("ACCEPTED     (UNEXPECTED) new starts with a length of 1", output)
        self.assertEqual(self.source(), self.good)

    def test_without_bazel_it_fails_and_leaves_the_source_alone(self):
        _, errors = (process := self.start("empty")).communicate(timeout=30)
        self.assertEqual(process.returncode, 1)
        self.assertEqual(self.source(), self.good)
        self.assertIn("was not built again", errors)


if __name__ == "__main__":
    unittest.main()
