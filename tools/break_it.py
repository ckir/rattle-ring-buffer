#!/usr/bin/env python3
"""The break-it check: puts one wrong change at a time into the program and builds.

There are six kinds of change:

- A bug in the code. The contracts have to catch it: the build has to fail
  with an open proof goal listed under the function named below, whose name
  is, or ends with, the name given.
- A weakened contract. The helpers at the end of src/main.rt, which restate
  each contract, have to catch it, in the same way. Those that `main`
  relies on are caught there, and that is the goal such an entry expects.
- A wrong spec, in specs/Lib.antt. The worked examples in proofs/Examples.antt
  have to catch it: the build has to report an error placed in that file. If
  the examples are emptied or removed, these entries are no longer refused for
  that reason, and the check fails.
- A weakened contract of `main`. No proof goal objects to it; the claim in
  proofs/Guarantee.antt has to, in the same way.
- A lemma taken away. Each handwritten lemma in proofs/Walk.antt is taken
  out of the line in proofs/Lib.antt that hands it to a function: a goal of
  that function has to open. The two proofs by induction also lose their
  recursive call: the tactic has to find no proof, on the changed line of
  proofs/Walk.antt. If the build ever accepts one of these, the lemma or the
  induction is no longer needed, and the README would be out of date.
- A change that no caller can see, marked ACCEPT: an empty buffer holds
  nothing wherever its `head` points. The build accepts it, and the check
  fails if it ever stops, since the README would then be out of date.

A build that fails for another reason, such as a syntax error, is reported as
WRONG REASON and fails the check.

Total means two things: the function returns, and it doesn't panic. So every
function has an entry that makes it panic, and every one but `sum` has an
entry that makes it never return. Each is refused only while the function
still has to keep that half, so together they guard the line `#![total]` and
catch a function that is let off either half, however that is written. `sum`
has no never-returns entry because a loop added to it has no invariant in
proofs/Invariants.antt, which fails the build for another reason; that it
returns is guarded by `main`, which is total and calls it. Before
anything is changed, the check also looks for the line and for the usual ways
to opt out, only to say so sooner and more clearly.

An entry may name another file to change, such as specs/Lib.antt or a proof file. Each changed
file is put back before the next entry is tried, and the unchanged program is
built again at the end, also on Ctrl-C, SIGTERM or SIGHUP, so bazel-bin/ring
is not left built from a bug. If that last build fails or is interrupted too,
the check says so and exits with a failure. Nothing can clean up on SIGKILL or
a power cut: then run `git checkout -- src/main.rt specs/Lib.antt proofs/` and
build again.

Run it from anywhere: python3 tools/break_it.py
Its own logic is tested by tools/test_break_it.py.
"""
import pathlib
import re
import signal
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SOURCE = ROOT / "src" / "main.rt"
ACCEPT = None
FILE = "file"
AT_CHANGE = "at the change"
MAIN_RT = "src/main.rt"
SIGNALS = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)

PUSH_BODY = "        self.slots[(self.head + self.len) % 16] = value;\n        self.len += 1;\n        true\n"

POP_MATCH = "    let first = match ring.pop() {\n        Some(value) => value,\n        None => 0,\n    };\n"
RETURNS = "    (first as u64 + held as u64 + total) as u8"
EXAMPLES = (FILE, "proofs/Examples.antt")
SPECS = "specs/Lib.antt"
WALK = "proofs/Walk.antt"
RULES = "proofs/Lib.antt"
LEMMA = (FILE, WALK, AT_CHANGE)

# (name, text to find exactly once, replacement, expected[, file]). The file is src/main.rt unless given.
# expected is (function, goal), or (FILE, a proof file that has to fail), or ACCEPT. With AT_CHANGE as a third
# part, the proof file has to fail on a line that the entry changed, with the tactic finding no proof.
BUGS = [
    ("new starts with a length of 1", "head: 0, len: 0 }", "head: 0, len: 1 }", ("impl-Ring-new", "returns")),
    ("len always returns 0", "        self.len\n    }", "        0\n    }", ("impl-Ring-len", "returns")),
    ("len returns more than 16", "        self.len\n    }", "        17\n    }", ("impl-Ring-len", "clause-bounded")),
    ("push without the full check", "        if self.len == 16 {\n            return false;\n        }\n", "",
     ("impl-Ring-push", "invariant_of-self")),
    ("push index without wrapping", "self.slots[(self.head + self.len) % 16] = value;",
     "self.slots[self.head + self.len] = value;", ("impl-Ring-push", "in_bounds-self-slots")),
    ("push refuses although there is room", PUSH_BODY, "        false\n", ("impl-Ring-push", "returns-clause-room")),
    ("push stores the value but returns false", "        self.len += 1;\n        true\n",
     "        self.len += 1;\n        false\n", ("impl-Ring-push", "returns-clause-room")),
    ("push on a full buffer returns true", "            return false;\n", "            return true;\n",
     ("impl-Ring-push", "clause-full")),
    ("push on a full buffer empties it", "            return false;\n",
     "            self.len = 0;\n            return false;\n", ("impl-Ring-push", "clause-full")),
    ("push on a full buffer drops a value", "            return false;\n",
     "            self.len = 15;\n            return false;\n", ("impl-Ring-push", "clause-full")),
    ("push on a full buffer wipes the slots", "            return false;\n",
     "            self.slots = [0; 16];\n            self.head = 0;\n            return false;\n",
     ("impl-Ring-push", "clause-full")),
    ("push drops its write", "        self.slots[(self.head + self.len) % 16] = value;\n", "",
     ("impl-Ring-push", "returns-clause-room")),
    ("push stores another value", "self.slots[(self.head + self.len) % 16] = value;",
     "self.slots[(self.head + self.len) % 16] = 0;", ("impl-Ring-push", "returns-clause-room")),
    ("push stores at the front", "self.slots[(self.head + self.len) % 16] = value;",
     "self.slots[self.head] = value;", ("impl-Ring-push", "returns-clause-room")),
    ("push with room wipes the other slots", "        self.slots[(self.head + self.len) % 16] = value;\n",
     "        self.slots = [0; 16];\n        self.head = 0;\n        self.slots[0] = value;\n",
     ("impl-Ring-push", "returns-clause-room")),
    ("pop that keeps len", "        self.len -= 1;\n", "", ("impl-Ring-pop", "returns-clause-some")),
    ("pop advances head without wrapping", "        self.head = (self.head + 1) % 16;\n",
     "        self.head = self.head + 1;\n", ("impl-Ring-pop", "invariant_of-self")),
    ("pop removes a value but returns None", "        Some(value)\n", "        None\n",
     ("impl-Ring-pop", "returns-clause-some")),
    ("pop reads the wrong slot", "let value = self.slots[self.head];", "let value = self.slots[0];",
     ("impl-Ring-pop", "returns-clause-some")),
    ("pop leaves head where it was", "        self.head = (self.head + 1) % 16;\n", "",
     ("impl-Ring-pop", "returns-clause-some")),
    ("pop on an empty buffer returns a value", "            return None;\n", "            return Some(0);\n",
     ("impl-Ring-pop", "clause-empty")),
    ("pop on an empty buffer adds to the length", "            return None;\n",
     "            self.len = 1;\n            return None;\n", ("impl-Ring-pop", "clause-empty")),
    ("sum starting from 1", "let mut total: u64 = 0;", "let mut total: u64 = 1;", ("sum", "loop-x-init")),
    ("sum that adds each item twice", "        total += x as u64;\n",
     "        total += x as u64;\n        total += x as u64;\n", ("sum", "loop-x-preserved")),
    ("sum returns 0", "    total\n}", "    0\n}", ("sum", "returns")),
    ("main with one push removed", "    ring.push(7);\n", "", ("main", "returns")),
    ("main pushes in another order", "    ring.push(5);\n    ring.push(6);\n", "    ring.push(6);\n    ring.push(5);\n",
     ("main", "returns")),
    ("main without its pop", POP_MATCH, "    let first = 5;\n", ("main", "returns")),
    ("main sums other items", "sum(&[1, 2, 3, 4, 0, 0, 0, 0])", "sum(&[1, 2, 3, 5, 0, 0, 0, 0])", ("main", "returns")),
    ("new never returns", "        Ring { slots: [0; 16], head: 0, len: 0 }", "        loop {}",
     ("impl-Ring-new", "loop-smaller")),
    ("len never returns", "        self.len\n    }", "        loop {}\n    }", ("impl-Ring-len", "loop-smaller")),
    ("push never returns", "        self.len += 1;\n        true", "        self.len += 1;\n        loop {}",
     ("impl-Ring-push", "loop-smaller")),
    ("pop never returns", "        Some(value)\n    }", "        loop {}\n    }", ("impl-Ring-pop", "loop-smaller")),
    ("sum may panic", "    total\n}", "    if total > 0 {\n        panic!();\n    }\n    total\n}",
     ("sum", "panic!abort-allowed")),
    ("main never returns", RETURNS, "    loop {}", ("main", "loop-smaller")),
    ("new panics", "        Ring { slots: [0; 16], head: 0, len: 0 }", "        panic!()",
     ("impl-Ring-new", "panic!abort-allowed")),
    ("len panics", "        self.len\n    }", "        panic!()\n    }", ("impl-Ring-len", "panic!abort-allowed")),
    ("push panics", "        self.len += 1;\n        true", "        self.len += 1;\n        panic!()",
     ("impl-Ring-push", "panic!abort-allowed")),
    ("pop panics", "        Some(value)\n    }", "        panic!()\n    }", ("impl-Ring-pop", "panic!abort-allowed")),
    ("main panics", RETURNS, "    panic!()", ("main", "panic!abort-allowed")),
    ("contract: new may hold anything", "ensures { result ≡ [] }\n    {\n        Ring { slots",
     "ensures { length result ≤ 16 }\n    {\n        Ring { slots", ("main", "returns")),
    ("contract: len may return less", "ensures { result ≡ length self.now }", "ensures { result ≤ length self.now }",
     ("main", "returns")),
    ("contract: len promises no bound", "        ensures bounded { result ≤ 16 }\n", "", ("length_of", "clause-bounded")),
    ("contract: push promises nothing at a length of 15", "ensures room { length self.old < 16 →",
     "ensures room { length self.old < 15 →", ("pushes", "clause-room")),
    ("contract: a push with room may return anything", "length self.old < 16 → (result ≡ true) × ",
     "length self.old < 16 → ", ("pushes", "clause-room")),
    ("contract: a push with room promises only the new length", "(self.new ≡ self.old ++ [ value ]) }",
     "(length self.new ≡ length self.old + 1) }", ("main", "returns")),
    ("contract: a full push may change the contents", "(result ≡ false) × (self.new ≡ self.old) }",
     "(result ≡ false) × (length self.new ≡ length self.old) }", ("pushes", "clause-full")),
    ("contract: a full push may return anything", "length self.old ≡ 16 → (result ≡ false) × ", "length self.old ≡ 16 → ",
     ("pushes", "clause-full")),
    ("contract: push forgets that the buffer held at most 16", "        ensures fits { length self.old ≤ 16 }\n", "",
     ("push_is_one_of_two_cases", "returns")),
    ("contract: push allows a buffer that held 17", "        ensures fits { length self.old ≤ 16 }\n",
     "        ensures fits { length self.old ≤ 17 }\n", ("pushes", "clause-fits")),
    ("contract: a full push promises nothing", "ensures full { length self.old ≡ 16 →",
     "ensures full { length self.old ≡ 17 →", ("pushes", "clause-full")),
    ("contract: an empty pop promises nothing", "ensures empty { length self.old ≡ 0 →",
     "ensures empty { length self.old ≡ 0 → length self.old ≡ 1 →", ("pops", "clause-empty")),
    ("contract: pop promises nothing for the last value", "ensures some { length self.old > 0 →",
     "ensures some { length self.old > 1 →", ("pops", "clause-some")),
    ("contract: pop promises nothing for a full buffer", "ensures some { length self.old > 0 →",
     "ensures some { length self.old > 0 → length self.old < 16 →", ("pops", "clause-some")),
    ("contract: pop may return any value", "(result ≡ get_elem? self.old 0) × ", "(result ≢ None) × ",
     ("main", "returns")),
    ("contract: pop promises only the new length", "× (self.new ≡ drop 1 self.old) }",
     "× (length self.new + 1 ≡ length self.old) }", ("pops", "clause-some")),
    ("contract: an empty pop may return anything", "length self.old ≡ 0 → (result ≡ None) × ", "length self.old ≡ 0 → ",
     ("pops", "clause-empty")),
    ("contract: an empty pop may change the buffer", "(result ≡ None) × (self.new ≡ self.old) }", "(result ≡ None) }",
     ("pops", "clause-empty")),
    ("contract: sum promises nothing for a large total", "    ensures { result ≡ specs.sum items.now }\n{\n    let mut total",
     "    ensures { specs.sum items.now < 100 → result ≡ specs.sum items.now }\n{\n    let mut total", ("total_of", "returns")),
    ("contract: main may exit with less", "    ensures { result ≡ 17 }", "    ensures { result ≤ 17 }",
     (FILE, "proofs/Guarantee.antt")),
    ("spec: walk steps by 2", "((head + 1) % 16) n", "((head + 2) % 16) n", EXAMPLES, SPECS),
    ("spec: walk always reads slot 0", "get_or slots head 0 ∷", "get_or slots 0 0 ∷", EXAMPLES, SPECS),
    ("spec: a walk of length 0 is not empty", "walk _ _ zero = []", "walk slots _ zero = slots", EXAMPLES, SPECS),
    ("spec: sum drops an item", "sum (x ∷ rest) = x + sum rest", "sum (x ∷ rest) = sum rest", EXAMPLES, SPECS),
    ("spec: sum of nothing is 1", "sum [] = 0", "sum [] = 1", EXAMPLES, SPECS),
    ("lemma: walk_length without its recursive call", "(suc m) = grind (walk_length slots ((head + 1) % 16) m)",
     "(suc m) = grind", LEMMA, WALK),
    ("lemma: walk_push without its recursive call",
     "grind (elements, walk_push slots ((head + 1) % 16) m value whole next fewer)", "grind (elements)", LEMMA, WALK),
    ("lemma: len is not given walk_length", "ruleset default_tactic = (auto, walk_length)",
     "ruleset default_tactic = (auto)", ("impl-Ring-len", "returns"), RULES),
    ("lemma: push is not given walk_length", "impl-Ring-push-default_tactic = (auto, walk_length, walk_push)",
     "impl-Ring-push-default_tactic = (auto, walk_push)", ("impl-Ring-push", "returns-clause-fits"), RULES),
    ("lemma: push is not given walk_push", "impl-Ring-push-default_tactic = (auto, walk_length, walk_push)",
     "impl-Ring-push-default_tactic = (auto, walk_length)", ("impl-Ring-push", "returns-clause-room"), RULES),
    ("lemma: pop is not given walk_first", "impl-Ring-pop-default_tactic = (auto, walk_first)",
     "impl-Ring-pop-default_tactic = (auto)", ("impl-Ring-pop", "returns-clause-some"), RULES),
    ("not observable: an empty pop moves head", "            return None;\n",
     "            self.head = (self.head + 1) % 16;\n            return None;\n", ACCEPT),
]


def build():
    try:
        done = subprocess.run(["bazel", "build", "//:ring"], cwd=ROOT, capture_output=True, text=True)
    except OSError as error:  # for example, bazel is not installed
        return 127, str(error)
    return done.returncode, done.stdout + done.stderr


ERROR = re.compile(r"error:")


def parts(bug):
    """An entry as (name, old, new, expected, file). The file is src/main.rt unless the entry names one."""
    name, old, new, expected, *file = bug
    return name, old, new, expected, file[0] if file else MAIN_RT


OPEN_GOALS = re.compile(r"error: `([^`]+)` has goals that (?:its tactic doesn't prove|proofs/ doesn't answer)$")
GOAL = re.compile(r"\s+goal (\S+), line \d+ :")
SNIPPET = re.compile(r"\d+ \|")
OPT_OUTS = ("#[partial]", "total_if", "panics_only_if", "#[unconfined]", "#![total(", "spec{")
COMMENT = re.compile(r"/\*.*?\*/|//[^\n]*", re.DOTALL)


def open_goals(output):
    """Maps each function that the build reports to the names of its open goals.

    A function's goals are the indented `goal NAME, line N :` lines below its
    error. A line that is not indented ends them, unless it is a line of the
    source that the compiler quotes, which starts with its number.
    """
    goals, current = {}, None
    for line in output.splitlines():
        header = OPEN_GOALS.match(line)
        if header:
            current = goals.setdefault(header.group(1), [])
        elif line and not line[0].isspace() and not SNIPPET.match(line):
            current = None
        elif current is not None:
            goal = GOAL.match(line)
            if goal:
                current.append(goal.group(1))
    return goals


NO_PROOF = "found no proof"


def proof_file_fails(output, file, lines=None):
    """Whether the build reports an error placed in this file: an `error:` line with the file's `-->` line next.

    The file's name anywhere else in the output does not count, and the words of the error are not read.
    With `lines` as (first, last), the error also has to be placed on one of those lines of the file,
    and it has to be the tactic's own: its line has to say that it found no proof.
    """
    shown = output.splitlines()
    for error, place in zip(shown, shown[1:]):
        at = ERROR.match(error) and re.match(rf"\s*--> (?:\S+/)?{re.escape(file)}:(\d+)", place)
        if at and (lines is None or (lines[0] <= int(at.group(1)) <= lines[1] and NO_PROOF in error)):
            return True
    return False


def details(output):
    """The lines of a build's output that say why it failed: errors, their places and open goals.

    Without any `error:` line (the build tool itself failed), its last five lines that are not empty.
    """
    lines, kept = output.splitlines(), []
    for before, line in zip([""] + lines, lines):
        if ERROR.match(line) or GOAL.match(line) or (ERROR.match(before) and line.lstrip().startswith("--> ")):
            kept.append(line)
    return kept or [line for line in lines if line.strip()][-5:]


def totality_problems(text):
    """What in a source text stops every function from being total, as far as reading it can tell.

    Comments don't count, and spaces inside a mark don't hide it. This is a
    convenience: the entries that make each function panic or never return are the guard.
    """
    lines = ["".join(line.split()) for line in COMMENT.sub("", text).splitlines()]
    problems = [] if "#![total]" in lines else ["it has no line `#![total]`"]
    return problems + [f"it uses `{word}`" for word in OPT_OUTS if any(word in line for line in lines)]


def changed_lines(good, old, new):
    """The lines (first, last) of the changed file that an entry's replacement is on. The build reports those."""
    first = good[:good.index(old)].count("\n") + 1
    return first, first + new.rstrip("\n").count("\n")


def verdict(code, output, expected, lines=None):
    """Returns (label, is_as_expected) for one build of one bug. `lines` are those the bug changed."""
    if expected is ACCEPT:
        return ("ACCEPTED", True) if code == 0 else ("REFUSED", False)
    if code == 0:
        return "ACCEPTED", False
    function, goal, *place = expected
    if function == FILE:
        if place == [AT_CHANGE]:
            refused = lines is not None and proof_file_fails(output, goal, lines)
        else:
            refused = proof_file_fails(output, goal)
        return ("REFUSED", True) if refused else ("WRONG REASON", False)
    named = open_goals(output).get(function, [])
    has_goal = any(name == goal or name.endswith("-" + goal) for name in named)
    return ("REFUSED", True) if has_goal else ("WRONG REASON", False)


_held = False     # signals are noted and not raised: set by the first signal, and during a write
_pending = False  # a signal was noted


def stop(signum, frame):
    """The first signal raises. Later ones are only noted, until release(), so that no clean-up is stopped."""
    global _held, _pending
    if _held:
        _pending = True
        return
    _held = True
    raise KeyboardInterrupt


def release():
    """Lets signals raise again. Returns whether one was noted meanwhile."""
    global _held, _pending
    _held = False  # first, so that no signal is noted after `_pending` is read
    noted, _pending = _pending, False
    return noted


def write_whole(path, text):
    """Writes a file with the signals held, so that nothing stops the write half way.

    A signal that arrives during the write is raised after it, and counts as the first signal.
    """
    global _held, _pending
    was_held, _held = _held, True
    try:
        path.write_text(text)
    finally:
        if not was_held:
            _held = False
            if _pending:
                _held, _pending = True, False
                raise KeyboardInterrupt


def restore(root, good):
    """Puts every file back, starting again if it is interrupted. Returns whether it was."""
    interrupted = False
    while True:
        try:
            for file, text in good.items():
                write_whole(root / file, text)
            return interrupted
        except KeyboardInterrupt:
            interrupted = True


def run(root, bugs, build, print_to=sys.stdout):
    """Tries each bug on its file under `root`. Returns (how many were not as expected, whether the final build passed).

    Each changed file is put back before the next bug is tried, and every file again at the end.
    After a first signal, later ones are held until the files are whole, and raised after the last build.
    """
    bugs = [parts(bug) for bug in bugs]
    good = {file: (root / file).read_text() for file in sorted({bug[4] for bug in bugs})}
    for name, old, new, _, file in bugs:
        if old == new or good[file].count(old) != 1:
            sys.exit(f"break_it: the text for '{name}' is not in {file} exactly once; update tools/break_it.py")
    wrong, interrupted = 0, False
    release()
    try:
        for name, old, new, expected, file in bugs:
            try:
                (root / file).write_text(good[file].replace(old, new))
                code, output = build()
            finally:
                write_whole(root / file, good[file])
            label, as_expected = verdict(code, output, expected, changed_lines(good[file], old, new))
            wrong += not as_expected
            if print_to:
                print(f"{label:<12} {'' if as_expected else '(UNEXPECTED) '}{name}", file=print_to, flush=True)
                for line in [] if as_expected else details(output):
                    print(f"    {line}", file=print_to, flush=True)
    finally:
        try:
            interrupted = restore(root, good)
            while True:  # a signal can raise inside release() itself
                try:
                    interrupted = release() or interrupted
                    break
                except KeyboardInterrupt:
                    interrupted = True
            # Every file is whole again here. The rebuild can be interrupted again.
            code, _ = build()
        except KeyboardInterrupt:
            # A signal in the build, or at any statement above. stop() holds later signals when it
            # raises, so nothing stops this restore.
            code = None
            restore(root, good)
        if code != 0:
            restored = " and ".join(good) + (" is" if len(good) == 1 else " are")
            print(f"break_it: {restored} restored, but the unchanged program was not built again"
                  " (the build was interrupted or failed); run `bazel build //:ring`", file=sys.stderr, flush=True)
        if interrupted:
            raise KeyboardInterrupt
    return wrong, code == 0


def main():
    for signum in SIGNALS:
        signal.signal(signum, stop)
    problems = totality_problems(SOURCE.read_text())
    if problems:
        sys.exit(f"break_it: src/main.rt is not total throughout: {'; '.join(problems)}")
    wrong, rebuilt = run(ROOT, BUGS, build)
    if not rebuilt:
        sys.exit(1)
    print(f"{len(BUGS) - wrong} of {len(BUGS)} as expected; every changed file restored, and the program built again")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print("break_it: interrupted", file=sys.stderr)
        sys.exit(130)
