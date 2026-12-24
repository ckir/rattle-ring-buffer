#!/usr/bin/env python3
"""Tests of the break-it check's own logic. They need no compiler.

Run them from anywhere: python3 tools/test_break_it.py
"""
import pathlib
import sys
import tempfile
import unittest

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

    def test_every_function_is_marked_total(self):
        self.assertEqual(break_it.unmarked_functions(break_it.SOURCE.read_text()), [])

    def test_a_function_without_the_mark_is_found(self):
        text = "#[total]\npub fn a() {}\n\n/// Doc.\nfn b() {}\n\n    #[test]\n    #[total]\n    fn c() {}\n    pub fn d(&self) {}\n"
        self.assertEqual(break_it.unmarked_functions(text), ["b", "d"])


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


if __name__ == "__main__":
    unittest.main()
