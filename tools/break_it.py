#!/usr/bin/env python3
"""The break-it check: puts one wrong change at a time into src/main.rt and builds.

There are three kinds of change:

- A bug in the code. The contracts have to catch it: the build has to fail
  with an open proof goal listed under the function named below, whose name
  is, or ends with, the name given.
- A weakened contract. The helpers at the end of src/main.rt, which restate
  each contract, have to catch it, in the same way. The two that `main`
  relies on are caught there first, since the tests are proved after it.
- A known limit, marked ACCEPT. Contracts see a `Ring` as its length, so they
  say nothing about which slots hold which values. The build accepts these,
  and the check fails if it ever stops accepting them, since the README would
  then be out of date.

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

An entry may name another file to change, such as specs/Lib.antt. Each changed
file is put back before the next entry is tried, and the unchanged program is
built again at the end, also on Ctrl-C, SIGTERM or SIGHUP, so bazel-bin/ring
is not left built from a bug. If that last build fails or is interrupted too,
the check says so and exits with a failure. Nothing can clean up on SIGKILL or
a power cut: then run `git checkout -- src/main.rt specs/Lib.antt` and build
again.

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
SIGNALS = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)

PUSH_BODY = "        self.slots[(self.head + self.len) % 8] = value;\n        self.len += 1;\n        true\n"

# (name, text to find exactly once, replacement, (function, goal) or ACCEPT)
BUGS = [
    ("new starts with a length of 1", "head: 0, len: 0 }", "head: 0, len: 1 }", ("impl-Ring-new", "returns")),
    ("len always returns 0", "        self.len\n    }", "        0\n    }", ("impl-Ring-len", "returns")),
    ("len returns more than 8", "        self.len\n    }", "        9\n    }", ("impl-Ring-len", "clause-bounded")),
    ("push without the full check", "        if self.len == 8 {\n            return false;\n        }\n", "",
     ("impl-Ring-push", "invariant_of-self")),
    ("push index without wrapping", "self.slots[(self.head + self.len) % 8] = value;",
     "self.slots[self.head + self.len] = value;", ("impl-Ring-push", "in_bounds-self-slots")),
    ("push refuses although there is room", PUSH_BODY, "        false\n", ("impl-Ring-push", "returns-clause-room")),
    ("push stores the value but returns false", "        self.len += 1;\n        true\n",
     "        self.len += 1;\n        false\n", ("impl-Ring-push", "returns-clause-room")),
    ("push on a full buffer returns true", "            return false;\n", "            return true;\n",
     ("impl-Ring-push", "clause-full")),
    ("push on a full buffer empties it", "            return false;\n",
     "            self.len = 0;\n            return false;\n", ("impl-Ring-push", "clause-full")),
    ("pop that keeps len", "        self.len -= 1;\n", "", ("impl-Ring-pop", "returns-clause-some")),
    ("pop advances head without wrapping", "        self.head = (self.head + 1) % 8;\n",
     "        self.head = self.head + 1;\n", ("impl-Ring-pop", "invariant_of-self")),
    ("pop removes a value but returns None", "        Some(value)\n", "        None\n",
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
    ("main without its pop", "    ring.pop();\n    let held", "    let held", ("main", "returns")),
    ("main sums other items", "sum(&[1, 2, 3, 4, 0, 0, 0, 0])", "sum(&[1, 2, 3, 5, 0, 0, 0, 0])", ("main", "returns")),
    ("new never returns", "        Ring { slots: [0; 8], head: 0, len: 0 }", "        loop {}",
     ("impl-Ring-new", "loop-smaller")),
    ("len never returns", "        self.len\n    }", "        loop {}\n    }", ("impl-Ring-len", "loop-smaller")),
    ("push never returns", "        self.len += 1;\n        true", "        self.len += 1;\n        loop {}",
     ("impl-Ring-push", "loop-smaller")),
    ("pop never returns", "        Some(value)", "        loop {}", ("impl-Ring-pop", "loop-smaller")),
    ("sum may panic", "    total\n}", "    if total > 0 {\n        panic!();\n    }\n    total\n}",
     ("sum", "panic!abort-allowed")),
    ("main never returns", "    (held as u64 + total) as u8", "    loop {}", ("main", "loop-smaller")),
    ("new panics", "        Ring { slots: [0; 8], head: 0, len: 0 }", "        panic!()",
     ("impl-Ring-new", "panic!abort-allowed")),
    ("len panics", "        self.len\n    }", "        panic!()\n    }", ("impl-Ring-len", "panic!abort-allowed")),
    ("push panics", "        self.len += 1;\n        true", "        self.len += 1;\n        panic!()",
     ("impl-Ring-push", "panic!abort-allowed")),
    ("pop panics", "        Some(value)", "        panic!()", ("impl-Ring-pop", "panic!abort-allowed")),
    ("main panics", "    (held as u64 + total) as u8", "    panic!()", ("main", "panic!abort-allowed")),
    ("push on a full buffer drops a value", "            return false;\n",
     "            self.len = 7;\n            return false;\n", ("impl-Ring-push", "clause-full")),
    ("contract: new may start at any length", "ensures { result ≡ 0 }\n    {\n        Ring { slots",
     "ensures { result ≤ 8 }\n    {\n        Ring { slots", ("main", "returns")),
    ("contract: len may return less", "ensures { result ≡ self.now }", "ensures { result ≤ self.now }",
     ("main", "returns")),
    ("contract: len promises no bound", "        ensures bounded { result ≤ 8 }\n", "", ("length_of", "clause-bounded")),
    ("contract: push promises nothing at a length of 7", "ensures room { self.old < 8 →",
     "ensures room { self.old < 7 →", ("pushes", "clause-room")),
    ("contract: a full push may change the length", "(result ≡ false) × (self.new ≡ self.old) }",
     "(result ≡ false) × (self.new > 0) }", ("pushes", "clause-full")),
    ("contract: a full push may return anything", "self.old ≡ 8 → (result ≡ false) × ", "self.old ≡ 8 → ",
     ("pushes", "clause-full")),
    ("contract: pop promises nothing for the last value", "ensures some { self.old > 0 →",
     "ensures some { self.old > 1 →", ("pops", "clause-some")),
    ("contract: pop promises nothing for a full buffer", "ensures some { self.old > 0 →",
     "ensures some { self.old > 0 → self.old < 8 →", ("pops", "clause-some")),
    ("contract: an empty pop may return anything", "self.old ≡ 0 → (result ≡ None) × ", "self.old ≡ 0 → ",
     ("pops", "clause-empty")),
    ("contract: sum promises nothing for a large total", "    ensures { result ≡ specs.sum items.now }\n{\n    let mut total",
     "    ensures { specs.sum items.now < 100 → result ≡ specs.sum items.now }\n{\n    let mut total", ("total_of", "returns")),
    ("known limit: pop reads the wrong slot", "let value = self.slots[self.head];", "let value = self.slots[0];", ACCEPT),
    ("known limit: push drops its write", "        self.slots[(self.head + self.len) % 8] = value;\n", "", ACCEPT),
    ("known limit: pop leaves head where it was", "        self.head = (self.head + 1) % 8;\n", "", ACCEPT),
    ("known limit: a full push wipes the slots", "            return false;\n",
     "            self.slots = [0; 8];\n            self.head = 0;\n            return false;\n", ACCEPT),
    ("known limit: an empty pop moves head", "            return None;\n",
     "            self.head = (self.head + 1) % 8;\n            return None;\n", ACCEPT),
    ("known limit: a push with room wipes the other slots", "        self.slots[(self.head + self.len) % 8] = value;\n",
     "        self.slots = [0; 8];\n        self.head = 0;\n        self.slots[0] = value;\n", ACCEPT),
]


def build():
    try:
        done = subprocess.run(["bazel", "build", "//:ring"], cwd=ROOT, capture_output=True, text=True)
    except OSError as error:  # for example, bazel is not installed
        return 127, str(error)
    return done.returncode, done.stdout + done.stderr


ERROR = re.compile(r"error:")
FILE = "file"
MAIN_RT = "src/main.rt"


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


def proof_file_fails(output, file):
    """Whether the build reports an error placed in this file: an `error:` line with the file's `-->` line next.

    The file's name anywhere else in the output does not count, and the words of the error are not read.
    """
    lines = output.splitlines()
    for error, place in zip(lines, lines[1:]):
        if ERROR.match(error) and re.match(rf"\s*--> (?:\S+/)?{re.escape(file)}:\d", place):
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


def verdict(code, output, expected):
    """Returns (label, is_as_expected) for one build of one bug."""
    if expected is ACCEPT:
        return ("ACCEPTED", True) if code == 0 else ("REFUSED", False)
    if code == 0:
        return "ACCEPTED", False
    function, goal = expected
    if function == FILE:
        return ("REFUSED", True) if proof_file_fails(output, goal) else ("WRONG REASON", False)
    named = open_goals(output).get(function, [])
    has_goal = any(name == goal or name.endswith("-" + goal) for name in named)
    return ("REFUSED", True) if has_goal else ("WRONG REASON", False)


def stop(signum, frame):
    raise KeyboardInterrupt


def write_whole(path, text):
    """Writes a file with the signals held off, so that nothing stops the write half way."""
    handlers = {signum: signal.signal(signum, signal.SIG_IGN) for signum in SIGNALS}
    try:
        path.write_text(text)
    finally:
        for signum, handler in handlers.items():
            signal.signal(signum, handler)


def run(root, bugs, build, print_to=sys.stdout):
    """Tries each bug on its file under `root`. Returns (how many were not as expected, whether the final build passed).

    Each changed file is put back before the next bug is tried, also when the build is interrupted.
    """
    bugs = [parts(bug) for bug in bugs]
    good = {file: (root / file).read_text() for file in sorted({bug[4] for bug in bugs})}
    for name, old, new, _, file in bugs:
        if old == new or good[file].count(old) != 1:
            sys.exit(f"break_it: the text for '{name}' is not in {file} exactly once; update tools/break_it.py")
    wrong = 0
    try:
        for name, old, new, expected, file in bugs:
            try:
                (root / file).write_text(good[file].replace(old, new))
                code, output = build()
            finally:
                write_whole(root / file, good[file])
            label, as_expected = verdict(code, output, expected)
            wrong += not as_expected
            if print_to:
                print(f"{label:<12} {'' if as_expected else '(UNEXPECTED) '}{name}", file=print_to, flush=True)
                for line in [] if as_expected else details(output):
                    print(f"    {line}", file=print_to, flush=True)
    finally:
        # Every file is whole again here. The rebuild can be interrupted again.
        try:
            code, _ = build()
        except KeyboardInterrupt:
            code = None
        if code != 0:
            restored = " and ".join(good) + (" is" if len(good) == 1 else " are")
            print(f"break_it: {restored} restored, but the unchanged program was not built again"
                  " (the build was interrupted or failed); run `bazel build //:ring`", file=sys.stderr, flush=True)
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
