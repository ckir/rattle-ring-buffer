#!/usr/bin/env python3
"""The break-it check: puts one wrong change at a time into src/main.rt and builds.

There are three kinds of change:

- A bug in the code. The contracts have to catch it: the build has to fail
  with an open proof goal listed under the function named below, whose name
  is, or ends with, the name given.
- A weakened contract. The proved tests at the end of src/main.rt have to
  catch it, in the same way.
- A known limit, marked ACCEPT. Contracts see a `Ring` as its length, so they
  say nothing about which slots hold which values. The build accepts these,
  and the check fails if it ever stops accepting them, since the README would
  then be out of date.

A build that fails for another reason, such as a syntax error, is reported as
WRONG REASON and fails the check. Before anything is changed, the check also
requires every function in src/main.rt to be marked `#[total]`, because
taking that mark away breaks no proof.

src/main.rt is restored and the unchanged program is built again at the end,
also on Ctrl-C, SIGTERM or SIGHUP, so bazel-bin/ring is not left built from a
bug. If that last build fails or is interrupted too, the check says so and
exits with a failure. Nothing can clean up on SIGKILL or a power cut: then run
`git checkout -- src/main.rt` and build again.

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
    ("len never returns", "        self.len\n    }", "        loop {}\n    }", ("impl-Ring-len", "loop-smaller")),
    ("push on a full buffer drops a value", "            return false;\n",
     "            self.len = 7;\n            return false;\n", ("impl-Ring-push", "clause-full")),
    ("contract: push promises nothing at a length of 7", "ensures room { self.old < 8 →",
     "ensures room { self.old < 7 →", ("fills_then_refuses", "prove-2")),
    ("contract: a full push may change the length", "(result ≡ false) × (self.new ≡ self.old) }",
     "(result ≡ false) × (self.new > 0) }", ("fills_then_refuses", "prove-3")),
    ("contract: a full push may return anything", "self.old ≡ 8 → (result ≡ false) × ", "self.old ≡ 8 → ",
     ("fills_then_refuses", "prove-3")),
    ("contract: pop promises nothing for the last value", "ensures some { self.old > 0 →",
     "ensures some { self.old > 1 →", ("empties_then_gives_nothing", "prove")),
    ("contract: an empty pop may return anything", "self.old ≡ 0 → (result ≡ None) × ", "self.old ≡ 0 → ",
     ("empties_then_gives_nothing", "prove")),
    ("contract: len promises no bound", "        ensures bounded { result ≤ 8 }\n", "", ("length_of", "returns")),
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


OPEN_GOALS = re.compile(r"error: `([^`]+)` has goals that (?:its tactic doesn't prove|proofs/ doesn't answer)$")
GOAL = re.compile(r"\s+goal (\S+), line \d+ :")
SNIPPET = re.compile(r"\d+ \|")
FUNCTION = re.compile(r"\s*(?:pub )?fn (\w+)")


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


def unmarked_functions(text):
    """The names of the functions in a source text that have no `#[total]` above them."""
    unmarked, marks = [], []
    for line in text.splitlines():
        stripped = line.strip()
        function = FUNCTION.match(line)
        if function:
            if "#[total]" not in marks:
                unmarked.append(function.group(1))
            marks = []
        elif stripped.startswith("#["):
            marks.append(stripped)
        else:
            marks = []
    return unmarked


def verdict(code, output, expected):
    """Returns (label, is_as_expected) for one build of one bug."""
    if expected is ACCEPT:
        return ("ACCEPTED", True) if code == 0 else ("REFUSED", False)
    if code == 0:
        return "ACCEPTED", False
    function, goal = expected
    named = open_goals(output).get(function, [])
    has_goal = any(name == goal or name.endswith("-" + goal) for name in named)
    return ("REFUSED", True) if has_goal else ("WRONG REASON", False)


def stop(signum, frame):
    raise KeyboardInterrupt


def run(source, bugs, build, print_to=sys.stdout):
    """Tries each bug on `source`. Returns (how many were not as expected, whether the final build passed)."""
    good = source.read_text()
    for name, old, new, _ in bugs:
        if old == new or good.count(old) != 1:
            sys.exit(f"break_it: the text for '{name}' is not in {source.name} exactly once; update tools/break_it.py")
    wrong = 0
    try:
        for name, old, new, expected in bugs:
            source.write_text(good.replace(old, new))
            label, as_expected = verdict(*build(), expected)
            wrong += not as_expected
            if print_to:
                print(f"{label:<12} {'' if as_expected else '(UNEXPECTED) '}{name}", file=print_to, flush=True)
    finally:
        # Nothing may stop the restore half way. The rebuild can be interrupted again.
        handlers = {signum: signal.signal(signum, signal.SIG_IGN) for signum in SIGNALS}
        source.write_text(good)
        for signum, handler in handlers.items():
            signal.signal(signum, handler)
        try:
            code, _ = build()
        except KeyboardInterrupt:
            code = None
        if code != 0:
            print(f"break_it: {source.name} is restored, but the unchanged program was not built again"
                  " (the build was interrupted or failed); run `bazel build //:ring`", file=sys.stderr, flush=True)
    return wrong, code == 0


def main():
    for signum in SIGNALS:
        signal.signal(signum, stop)
    unmarked = unmarked_functions(SOURCE.read_text())
    if unmarked:
        sys.exit(f"break_it: these functions in src/main.rt are not marked #[total]: {', '.join(unmarked)}")
    wrong, rebuilt = run(SOURCE, BUGS, build)
    if not rebuilt:
        sys.exit(1)
    print(f"{len(BUGS) - wrong} of {len(BUGS)} as expected; src/main.rt restored and built again")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print("break_it: interrupted", file=sys.stderr)
        sys.exit(130)
