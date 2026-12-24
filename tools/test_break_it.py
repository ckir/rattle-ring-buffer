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
PROOF_FILE_REFUSAL = (pathlib.Path(__file__).resolve().parent / "proof_file_refusal.txt").read_text()
LEMMA_REFUSAL = (pathlib.Path(__file__).resolve().parent / "lemma_refusal.txt").read_text()


class RealOutput(unittest.TestCase):
    """tools/real_refusal.txt is what a build printed for the bug 'push on a full buffer returns true'."""

    def test_its_goal_is_found_under_its_function(self):
        self.assertEqual(break_it.open_goals(REAL_REFUSAL), {"impl-Ring-push": ["returns-then-len-eq8-clause-full"]})

    def test_it_counts_as_a_refusal_only_for_that_clause(self):
        self.assertEqual(break_it.verdict(1, REAL_REFUSAL, ("impl-Ring-push", "clause-full")), ("REFUSED", True))
        self.assertEqual(break_it.verdict(1, REAL_REFUSAL, ("impl-Ring-push", "clause-room")), ("WRONG REASON", False))
        self.assertEqual(break_it.verdict(1, REAL_REFUSAL, ("impl-Ring-pop", "clause-full")), ("WRONG REASON", False))


class ProofFile(unittest.TestCase):
    """tools/proof_file_refusal.txt is what a build printed with the status in proofs/Guarantee.antt changed."""

    GUARANTEE = ("file", "proofs/Guarantee.antt")

    def test_the_real_failure_counts_for_its_file_only(self):
        self.assertEqual(break_it.verdict(1, PROOF_FILE_REFUSAL, self.GUARANTEE), ("REFUSED", True))
        self.assertEqual(break_it.verdict(1, PROOF_FILE_REFUSAL, ("file", "proofs/Examples.antt")), ("WRONG REASON", False))
        self.assertEqual(break_it.verdict(1, PROOF_FILE_REFUSAL, ("main", "returns")), ("WRONG REASON", False))

    def test_a_path_in_front_of_the_file_is_allowed_and_a_longer_name_is_not(self):
        self.assertTrue(break_it.proof_file_fails("error: x\n  --> /a/b/proofs/Guarantee.antt:3:1", "proofs/Guarantee.antt"))
        self.assertTrue(break_it.proof_file_fails("error: x\n --> proofs/Guarantee.antt:3:1", "proofs/Guarantee.antt"))
        self.assertFalse(break_it.proof_file_fails("error: x\n  --> old_proofs/Guarantee.antt:3:1", "proofs/Guarantee.antt"))
        self.assertFalse(break_it.proof_file_fails("error: x\n  --> proofs/Guarantee.antt.bak:3:1", "proofs/Guarantee.antt"))

    def test_the_bare_name_elsewhere_does_not_count(self):
        for output in ("ERROR: checking proofs/Guarantee.antt:1:1 failed",
                       "error: x\n      see proofs/Guarantee.antt:3:1",
                       "note\n  --> proofs/Guarantee.antt:3:1",
                       "error: x\n  --> src/main.rt:3:1\n  --> proofs/Guarantee.antt:3:1",
                       REAL_REFUSAL):
            self.assertEqual(break_it.verdict(1, output, self.GUARANTEE), ("WRONG REASON", False), output[:40])

    def test_a_build_that_passes_is_accepted(self):
        self.assertEqual(break_it.verdict(0, PROOF_FILE_REFUSAL, self.GUARANTEE), ("ACCEPTED", False))

    def test_a_failure_at_the_changed_lines_counts(self):
        """tools/lemma_refusal.txt is what a build printed with the recursive call taken out of `walk_length`, on line 13."""
        self.assertTrue(break_it.proof_file_fails(LEMMA_REFUSAL, "proofs/Walk.antt"))
        for lines, counts in (((13, 13), True), ((12, 14), True), ((14, 30), False), ((1, 12), False)):
            self.assertEqual(break_it.proof_file_fails(LEMMA_REFUSAL, "proofs/Walk.antt", lines), counts, lines)
        self.assertFalse(break_it.proof_file_fails(LEMMA_REFUSAL, "proofs/Lib.antt", (13, 13)))


class Details(unittest.TestCase):
    def test_errors_their_places_and_goals_are_kept(self):
        self.assertEqual(break_it.details(TWO_FUNCTIONS), [
            PUSH_ERROR, "  --> src/main.rt:40:5", "    goal returns-clause-room, line 46 : ⟦self.old < 8 → ..⟧",
            MAIN_ERROR, "    goal returns, line 90 : ⟦result ≡ 12⟧"])

    def test_a_proof_file_failure_keeps_its_place(self):
        kept = break_it.details(PROOF_FILE_REFUSAL)
        self.assertEqual(len(kept), 2)
        self.assertTrue(kept[0].startswith("error: computed as far as they go"))
        self.assertEqual(kept[1].strip(), "--> proofs/Guarantee.antt:19:13")

    def test_without_an_error_line_the_last_lines_are_kept(self):
        output = "\n".join(f"line {n}" for n in range(1, 9)) + "\n\n"
        self.assertEqual(break_it.details(output), ["line 4", "line 5", "line 6", "line 7", "line 8"])
        self.assertEqual(break_it.details(""), [])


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

    def test_a_proof_file_failure_elsewhere_in_the_file_is_the_wrong_reason(self):
        at_change = (break_it.FILE, "proofs/Walk.antt", break_it.AT_CHANGE)
        self.assertEqual(break_it.verdict(1, LEMMA_REFUSAL, at_change, (13, 13)), ("REFUSED", True))
        self.assertEqual(break_it.verdict(1, LEMMA_REFUSAL, at_change, (20, 24)), ("WRONG REASON", False))
        self.assertEqual(break_it.verdict(1, LEMMA_REFUSAL, at_change), ("WRONG REASON", False))  # no lines: not judged
        self.assertEqual(break_it.verdict(0, "", at_change, (13, 13)), ("ACCEPTED", False))
        # Another kind of error on the changed line, such as a misspelt name, is not the lemma being needed.
        for other in ("error: `grindd` is not in scope\n  --> proofs/Walk.antt:13:34",
                      "error: found no proof\n      a note\n  --> proofs/Walk.antt:13:34"):
            self.assertEqual(break_it.verdict(1, other, at_change, (13, 13)), ("WRONG REASON", False), other)
        # Without AT_CHANGE the place inside the file is not read, as before.
        self.assertEqual(break_it.verdict(1, LEMMA_REFUSAL, (break_it.FILE, "proofs/Walk.antt"), (20, 24)), ("REFUSED", True))

    def test_a_known_limit_has_to_be_accepted(self):
        self.assertEqual(break_it.verdict(0, "", break_it.ACCEPT), ("ACCEPTED", True))
        self.assertEqual(break_it.verdict(1, TWO_FUNCTIONS, break_it.ACCEPT), ("REFUSED", False))


class Table(unittest.TestCase):
    def test_every_bug_changes_the_source_exactly_once(self):
        for name, old, new, _, file in map(break_it.parts, break_it.BUGS):
            self.assertNotEqual(old, new, name)
            self.assertEqual((break_it.ROOT / file).read_text().count(old), 1, name)

    def test_names_are_distinct_and_both_kinds_are_present(self):
        names = [bug[0] for bug in break_it.BUGS]
        self.assertEqual(len(names), len(set(names)))
        self.assertTrue(any(bug[3] is break_it.ACCEPT for bug in break_it.BUGS))
        self.assertTrue(any(bug[3] is not break_it.ACCEPT for bug in break_it.BUGS))

    def test_the_spec_and_the_guarantee_have_entries(self):
        expected = [bug[3] for bug in break_it.BUGS if bug[3] and bug[3][0] == break_it.FILE]
        self.assertGreaterEqual(expected.count((break_it.FILE, "proofs/Examples.antt")), 5)
        self.assertEqual(expected.count((break_it.FILE, "proofs/Guarantee.antt")), 1)
        self.assertTrue(all(break_it.parts(bug)[4] == "specs/Lib.antt" for bug in break_it.BUGS if bug[0].startswith("spec:")))

    def test_the_source_is_total_throughout(self):
        self.assertEqual(break_it.totality_problems(break_it.SOURCE.read_text()), [])

    def test_each_lemma_has_an_entry_for_its_rule_set_and_each_induction_for_its_call(self):
        bugs = [break_it.parts(bug) for bug in break_it.BUGS]
        calls = [bug for bug in bugs if bug[4] == "proofs/Walk.antt"]
        self.assertEqual(len(calls), 2)
        for name, old, new, expected, _ in calls:
            self.assertEqual(expected, (break_it.FILE, "proofs/Walk.antt", break_it.AT_CHANGE), name)
        self.assertEqual(sorted(lemma for lemma in ("walk_length", "walk_push") for _, old, new, _, _ in calls
                                if lemma + " slots" in old.split("grind", 1)[1] and lemma + " slots" not in new.split("grind", 1)[1]),
                         ["walk_length", "walk_push"])
        sets = [bug for bug in bugs if bug[4] == "proofs/Lib.antt"]
        removed = sorted((old.split(" = ")[0].split()[-1], (set(old.split("(")[1].split(")")[0].split(", "))
                                                            - set(new.split("(")[1].split(")")[0].split(", "))).pop())
                         for _, old, new, _, _ in sets)
        self.assertEqual(removed, [("default_tactic", "walk_length"), ("impl-Ring-pop-default_tactic", "walk_first"),
                                   ("impl-Ring-push-default_tactic", "walk_length"),
                                   ("impl-Ring-push-default_tactic", "walk_push")])
        self.assertEqual(sorted(expected for _, _, _, expected, _ in sets),
                         [("impl-Ring-len", "returns"), ("impl-Ring-pop", "returns-clause-some"),
                          ("impl-Ring-push", "returns-clause-fits"), ("impl-Ring-push", "returns-clause-room")])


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
            return {bug[3][0] for bug in break_it.BUGS if bug[3] and bug[3][1] == goal}
        self.assertEqual(guarded("panic!abort-allowed"), functions)
        self.assertEqual(guarded("loop-smaller"), functions - {"sum"})


class Signals(unittest.TestCase):
    """What a signal does: the first one raises, later ones are noted until release()."""

    def setUp(self):
        self.before = {signum: signal.signal(signum, break_it.stop) for signum in break_it.SIGNALS}
        break_it.release()

    def tearDown(self):
        break_it.release()
        for signum, handler in self.before.items():
            signal.signal(signum, handler)

    class Slow:
        text = None

        def write_text(self, text):
            for signum in break_it.SIGNALS:
                os.kill(os.getpid(), signum)
            self.text = text

    def test_the_first_signal_raises_and_later_ones_are_noted(self):
        with self.assertRaises(KeyboardInterrupt):
            os.kill(os.getpid(), signal.SIGTERM)
            time.sleep(1)
        os.kill(os.getpid(), signal.SIGHUP)   # must not raise
        os.kill(os.getpid(), signal.SIGINT)
        self.assertTrue(break_it.release())
        self.assertFalse(break_it.release())
        with self.assertRaises(KeyboardInterrupt):
            os.kill(os.getpid(), signal.SIGINT)
            time.sleep(1)

    def test_a_signal_during_a_write_is_raised_after_it(self):
        slow = self.Slow()
        with self.assertRaises(KeyboardInterrupt):
            break_it.write_whole(slow, "whole")
        self.assertEqual(slow.text, "whole")
        os.kill(os.getpid(), signal.SIGTERM)   # held from the raise on, as after any first signal
        self.assertTrue(break_it.release())

    def test_a_write_after_the_first_signal_is_not_stopped_and_stays_held(self):
        with self.assertRaises(KeyboardInterrupt):
            os.kill(os.getpid(), signal.SIGTERM)
            time.sleep(1)
        slow = self.Slow()
        break_it.write_whole(slow, "whole")
        self.assertEqual(slow.text, "whole")
        os.kill(os.getpid(), signal.SIGHUP)   # still held after the write
        self.assertTrue(break_it.release())

    def test_a_write_with_no_signal_leaves_nothing_held(self):
        class Plain:
            def write_text(self, text):
                pass
        break_it.write_whole(Plain(), "whole")
        with self.assertRaises(KeyboardInterrupt):
            os.kill(os.getpid(), signal.SIGTERM)
            time.sleep(1)


class Run(unittest.TestCase):
    """run() with a build that is faked, on a small project of two files."""

    GOOD = "let a = 1;\nlet b = 2;\n"
    SPEC = "sum [] = 0\n"
    BUGS = [("first", "a = 1", "a = 9", ("f", "returns")), ("limit", "b = 2", "b = 8", break_it.ACCEPT)]
    WITH_SPEC = [("spec", "= 0", "= 1", ("file", "proofs/Examples.antt"), "specs/Lib.antt")] + BUGS
    REFUSAL = "error: `f` has goals that its tactic doesn't prove\n    goal returns, line 1 : x"
    SPEC_REFUSAL = "error: they differ\n  --> proofs/Examples.antt:2:3"

    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self.folder.name)
        (self.root / "src").mkdir()
        (self.root / "specs").mkdir()
        self.source = self.root / "src" / "main.rt"
        self.spec = self.root / "specs" / "Lib.antt"
        self.source.write_text(self.GOOD)
        self.spec.write_text(self.SPEC)
        self.seen = []

    def tearDown(self):
        self.folder.cleanup()

    def build(self, answers):
        def fake():
            text = self.source.read_text()
            self.seen.append(text if self.spec.read_text() == self.SPEC else (text, self.spec.read_text()))
            return answers(self.seen[-1])
        return fake

    def honest(self, text):
        if isinstance(text, tuple):
            return 1, self.SPEC_REFUSAL
        return (1, self.REFUSAL) if "a = 9" in text else (0, "")

    def test_all_as_expected(self):
        wrong, rebuilt = break_it.run(self.root, self.BUGS, self.build(self.honest), print_to=None)
        self.assertEqual((wrong, rebuilt), (0, True))
        self.assertEqual(self.seen, ["let a = 9;\nlet b = 2;\n", "let a = 1;\nlet b = 8;\n", self.GOOD])
        self.assertEqual(self.source.read_text(), self.GOOD)

    def test_an_entry_on_another_file_changes_only_that_file_and_is_undone_before_the_next(self):
        wrong, rebuilt = break_it.run(self.root, self.WITH_SPEC, self.build(self.honest), print_to=None)
        self.assertEqual((wrong, rebuilt), (0, True))
        self.assertEqual(self.seen, [(self.GOOD, "sum [] = 1\n"), "let a = 9;\nlet b = 2;\n",
                                     "let a = 1;\nlet b = 8;\n", self.GOOD])
        self.assertEqual(self.spec.read_text(), self.SPEC)

    def test_an_entry_on_a_proof_file_is_judged_at_the_lines_it_changed(self):
        (self.root / "proofs").mkdir()
        proof = self.root / "proofs" / "Walk.antt"
        proof.write_text("one\ntwo\nthree = grind (three)\nfour = grind (four)\n")
        entry = [("call", "three = grind (three)", "three = grind", ("file", "proofs/Walk.antt", break_it.AT_CHANGE),
                  "proofs/Walk.antt")]
        for line, wrong in ((3, 0), (4, 1), (2, 1)):
            refusal = f"error: found no proof\n  --> proofs/Walk.antt:{line}:9"
            answers = lambda text, refusal=refusal: (1, refusal) if "three = grind\n" in proof.read_text() else (0, "")
            self.assertEqual(break_it.run(self.root, entry, self.build(answers), print_to=None), (wrong, True), line)
        # The lines are those of the changed file: two lines replaced by one are judged on that one.
        entry = [("two", "two\nthree = grind (three)", "x", ("file", "proofs/Walk.antt", break_it.AT_CHANGE), "proofs/Walk.antt")]
        for line, wrong in ((2, 0), (3, 1), (4, 1), (1, 1)):
            refusal = f"error: found no proof\n  --> proofs/Walk.antt:{line}:9"
            answers = lambda text, refusal=refusal: (1, refusal) if "three" not in proof.read_text() else (0, "")
            self.assertEqual(break_it.run(self.root, entry, self.build(answers), print_to=None), (wrong, True), line)

    def test_the_changed_lines_are_those_of_the_replacement(self):
        good = "one\ntwo\nthree\nfour\n"
        self.assertEqual(break_it.changed_lines(good, "two", "x"), (2, 2))
        self.assertEqual(break_it.changed_lines(good, "wo\nthr", "x"), (2, 2))       # starts and ends inside a line
        self.assertEqual(break_it.changed_lines(good, "two", "x\ny\nz"), (2, 4))     # a longer replacement
        self.assertEqual(break_it.changed_lines(good, "two\n", "x\ny\n"), (2, 3))    # a last line break adds no line
        self.assertEqual(break_it.changed_lines(good, "two\n", ""), (2, 2))          # a deletion: the line now there

    def test_a_bug_that_is_accepted_is_counted(self):
        wrong, rebuilt = break_it.run(self.root, self.BUGS, self.build(lambda text: (0, "")), print_to=None)
        self.assertEqual((wrong, rebuilt), (1, True))

    def test_a_known_limit_that_is_refused_is_counted(self):
        def answers(text):
            return (0, "") if text == self.GOOD else (1, self.REFUSAL)
        wrong, rebuilt = break_it.run(self.root, self.BUGS, self.build(answers), print_to=None)
        self.assertEqual((wrong, rebuilt), (1, True))

    def test_the_last_build_is_of_the_unchanged_source_and_its_failure_is_reported(self):
        def answers(text):
            return (1, "broken") if text == self.GOOD else self.honest(text)
        errors = io.StringIO()
        with contextlib.redirect_stderr(errors):
            wrong, rebuilt = break_it.run(self.root, self.WITH_SPEC, self.build(answers), print_to=None)
        self.assertEqual(self.seen[-1], self.GOOD)
        self.assertEqual((wrong, rebuilt), (0, False))
        self.assertIn("specs/Lib.antt and src/main.rt are restored", errors.getvalue())

    def test_a_second_interrupt_before_the_restore_still_restores(self):
        # A second signal can arrive after the build was interrupted and before the file is put back.
        for file, bugs in (("src/main.rt", self.BUGS), ("specs/Lib.antt", self.WITH_SPEC)):
            with self.subTest(file=file):
                self.seen.clear()
                real, calls = break_it.write_whole, []

                def interrupted_once(path, text):
                    calls.append(path)
                    if len(calls) == 1:
                        raise KeyboardInterrupt
                    real(path, text)

                def build(text):
                    if len(self.seen) == 1:
                        raise KeyboardInterrupt
                    return 0, ""

                with mock.patch.object(break_it, "write_whole", interrupted_once):
                    with self.assertRaises(KeyboardInterrupt):
                        break_it.run(self.root, bugs, self.build(build), print_to=None)
                self.assertEqual(self.source.read_text(), self.GOOD)
                self.assertEqual(self.spec.read_text(), self.SPEC)
                self.assertEqual(self.seen[-1], self.GOOD)

    def test_a_signal_anywhere_in_the_clean_up_is_reported(self):
        # Stands for a signal at any statement of the clean-up that is outside restore() and release().
        real, calls = break_it.restore, []

        def interrupted_once(root, good):
            calls.append(1)
            if len(calls) == 1:
                self.spec.write_text("left changed\n")   # as if an earlier restore had been skipped
                raise KeyboardInterrupt
            return real(root, good)

        errors = io.StringIO()
        with mock.patch.object(break_it, "restore", interrupted_once), contextlib.redirect_stderr(errors):
            wrong, rebuilt = break_it.run(self.root, self.WITH_SPEC, self.build(self.honest), print_to=None)
        self.assertFalse(rebuilt)
        self.assertIn("was not built again", errors.getvalue())
        self.assertEqual(self.spec.read_text(), self.SPEC)
        self.assertEqual(self.source.read_text(), self.GOOD)

    def test_a_signal_while_letting_go_still_builds_again(self):
        # stop() can raise inside release(), between its two statements.
        real, calls = break_it.release, []

        def interrupted_once():
            calls.append(1)
            if len(calls) == 2:   # the first is at the start of run()
                raise KeyboardInterrupt
            return real()

        with mock.patch.object(break_it, "release", interrupted_once):
            with self.assertRaises(KeyboardInterrupt):
                break_it.run(self.root, self.BUGS, self.build(self.honest), print_to=None)
        self.assertEqual(self.seen[-1], self.GOOD)
        self.assertEqual(len(self.seen), 3)   # both entries, then the unchanged program

    def test_an_interrupt_during_the_restore_of_a_finished_run_is_not_lost(self):
        real, calls = break_it.write_whole, []

        def interrupted_late(path, text):
            calls.append(path)
            real(path, text)
            if len(calls) == 3:   # the first restore after both entries were tried
                raise KeyboardInterrupt

        with mock.patch.object(break_it, "write_whole", interrupted_late):
            with self.assertRaises(KeyboardInterrupt):
                break_it.run(self.root, self.BUGS, self.build(self.honest), print_to=None)
        self.assertEqual(self.source.read_text(), self.GOOD)

    def test_an_interrupt_restores_every_file_and_builds_again(self):
        for stop_at in ((self.GOOD, "sum [] = 1\n"), "let a = 1;\nlet b = 8;\n"):
            def answers(text):
                if text == stop_at:
                    raise KeyboardInterrupt
                return self.honest(text)
            with self.assertRaises(KeyboardInterrupt):
                break_it.run(self.root, self.WITH_SPEC, self.build(answers), print_to=None)
            self.assertEqual(self.source.read_text(), self.GOOD)
            self.assertEqual(self.spec.read_text(), self.SPEC)
            self.assertEqual(self.seen[-1], self.GOOD)

    def test_a_bug_whose_text_is_missing_stops_before_anything_is_changed(self):
        for gone in (("gone", "c = 3", "c = 4", break_it.ACCEPT),
                     ("gone", "= 7", "= 8", break_it.ACCEPT, "specs/Lib.antt"),
                     ("gone", "a = 1", "a = 2", break_it.ACCEPT, "specs/Lib.antt")):
            with self.assertRaises(SystemExit) as stopped:
                break_it.run(self.root, self.WITH_SPEC + [gone], self.build(self.honest), print_to=None)
            self.assertIn(f"is not in {gone[4] if len(gone) > 4 else 'src/main.rt'} exactly once", stopped.exception.code)
            self.assertEqual(self.seen, [])
            self.assertEqual(self.source.read_text(), self.GOOD)

    def test_an_unexpected_entry_prints_what_the_build_said(self):
        printed = io.StringIO()
        break_it.run(self.root, self.BUGS, self.build(lambda text: (0, "") if text == self.GOOD else (1, "error: other\n  --> src/main.rt:1:1\nmore")),
                     print_to=printed)
        self.assertIn("WRONG REASON (UNEXPECTED) first\n    error: other\n      --> src/main.rt:1:1\n", printed.getvalue())
        self.assertNotIn("more", printed.getvalue())

    def test_an_expected_entry_prints_one_line(self):
        printed = io.StringIO()
        break_it.run(self.root, self.BUGS, self.build(self.honest), print_to=printed)
        self.assertEqual(printed.getvalue(), "REFUSED      first\nACCEPTED     limit\n")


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
                self.ran = ran
                with self.assertRaises(SystemExit) as exit_:
                    break_it.main()
        return exit_.exception.code, printed.getvalue(), ran.call_count

    def test_all_as_expected_exits_with_0(self):
        code, printed, calls = self.status((0, True))
        self.assertEqual((code, calls), (0, 1))
        self.assertIn(f"{len(break_it.BUGS)} of {len(break_it.BUGS)} as expected", printed)
        self.assertEqual(self.ran.call_args.args[0], break_it.ROOT)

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
good = all((root / "good" / file).read_text() == (root / file).read_text() for file in {files!r})
hang = (root / "hang").exists()  # read before the log is written: the test removes it once it sees the line
if (root / "hang_on").exists() and (root / "hang_on").read_text() in {files!r}:
    file = (root / "hang_on").read_text()
    hang = (root / "good" / file).read_text() != (root / file).read_text()
    if hang:
        (root / "hanging").write_text("")   # only now is this build known to wait for the signal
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
        for name in ("tools", "bin", "empty"):
            (self.root / name).mkdir()
        shutil.copy(break_it.ROOT / "tools" / "break_it.py", self.root / "tools")
        self.files = sorted({break_it.parts(bug)[4] for bug in break_it.BUGS})
        for file in self.files:
            for folder in (self.root, self.root / "good"):
                (folder / file).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(break_it.ROOT / file, folder / file)
        self.good = break_it.SOURCE.read_text()
        bazel = self.root / "bin" / "bazel"
        bazel.write_text(FAKE_BAZEL.format(python=sys.executable, root=str(self.root), files=self.files))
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

    def changed(self):
        return [file for file in self.files if (self.root / file).read_text() != (self.root / "good" / file).read_text()]

    def test_each_signal_restores_the_source_and_builds_it_again(self):
        for signum in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            with self.subTest(signal=signum):
                (self.root / "log").unlink(missing_ok=True)
                (self.root / "hang").write_text("")
                process = self.start("bin")
                self.wait_for_builds(1)
                self.assertNotEqual(self.changed(), [])
                (self.root / "hang").unlink()
                process.send_signal(signum)
                _, errors = process.communicate(timeout=15)
                self.assertEqual(process.returncode, 130)
                self.assertEqual(self.changed(), [])
                self.assertEqual(self.builds(), ["changed", "good"])
                self.assertIn("break_it: interrupted", errors)
                self.assertNotIn("was not built again", errors)

    def changed_file_is_restored_on_a_signal(self, file):
        self.assertIn(file, self.files)
        (self.root / "hang_on").write_text(file)
        process = self.start("bin")
        deadline = time.monotonic() + 60
        while not (self.root / "hanging").exists():
            self.assertLess(time.monotonic(), deadline, f"no entry ever changed {file}")
            time.sleep(0.01)
        self.assertEqual(self.changed(), [file])
        while self.builds()[-1:] != ["changed"]:   # the stand-in writes its log line after that file
            self.assertLess(time.monotonic(), deadline, "the build of the changed file was never logged")
            time.sleep(0.01)
        (self.root / "hang_on").unlink()
        process.send_signal(signal.SIGTERM)
        _, errors = process.communicate(timeout=15)
        self.assertEqual(process.returncode, 130)
        self.assertEqual(self.changed(), [])
        self.assertEqual(self.builds()[-2:], ["changed", "good"])
        self.assertNotIn("was not built again", errors)

    def test_a_signal_during_an_entry_on_the_spec_restores_it(self):
        self.changed_file_is_restored_on_a_signal("specs/Lib.antt")

    def test_a_signal_during_an_entry_on_a_proof_restores_it(self):
        self.changed_file_is_restored_on_a_signal("proofs/Walk.antt")

    def test_a_second_signal_during_the_last_build_is_reported(self):
        (self.root / "hang").write_text("")
        process = self.start("bin")
        self.wait_for_builds(1)
        process.send_signal(signal.SIGTERM)
        self.wait_for_builds(2)
        process.send_signal(signal.SIGTERM)
        _, errors = process.communicate(timeout=15)
        self.assertEqual(process.returncode, 130)
        self.assertEqual(self.changed(), [])
        self.assertEqual(self.builds(), ["changed", "good"])
        self.assertIn("was not built again", errors)

    def test_a_build_that_always_passes_fails_the_check(self):
        (self.root / "bin" / "bazel").write_text(f"#!{sys.executable}\n")
        output, _ = (process := self.start("bin")).communicate(timeout=30)
        self.assertEqual(process.returncode, 1)
        self.assertIn("ACCEPTED     (UNEXPECTED) new starts with a length of 1", output)
        self.assertEqual(self.changed(), [])

    def test_without_bazel_it_fails_and_leaves_the_source_alone(self):
        _, errors = (process := self.start("empty")).communicate(timeout=30)
        self.assertEqual(process.returncode, 1)
        self.assertEqual(self.changed(), [])
        self.assertIn("was not built again", errors)


if __name__ == "__main__":
    unittest.main()
