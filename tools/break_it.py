#!/usr/bin/env python3
"""The break-it check: puts one bug at a time into src/main.rt and builds.

A bug counts as refused only if the build fails with an open proof goal that
is listed under the error for the function named below, and whose name is, or
ends with, the name given. A build that fails for another reason,
such as a syntax error, is reported as WRONG REASON and fails the check.

The bugs marked ACCEPT show the known limit: contracts see a `Ring` as its
length, so they say nothing about which slots hold which values. The build
accepts those bugs, and the check fails if it ever stops accepting them, since
the README would then be out of date.

src/main.rt is restored and the unchanged program is built again at the end,
also on Ctrl-C, SIGTERM or SIGHUP, so bazel-bin/ring is not left built from a
bug. If that last build fails or is interrupted too, the check says so and
exits with a failure. Nothing can clean up on SIGKILL or a power cut: then run
`git checkout -- src/main.rt` and build again.
Run it from anywhere: python3 tools/break_it.py
"""
import pathlib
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


def open_goals(output):
    """Maps each function that the build reports to the names of its open goals."""
    goals, current = {}, None
    for line in output.splitlines():
        if line.startswith("error:"):
            current = None
            parts = line.split("`")
            if len(parts) >= 3 and parts[2].startswith(" has goals that its tactic doesn't prove"):
                current = goals.setdefault(parts[1], [])
        elif current is not None and line.strip().startswith("goal "):
            current.append(line.split()[1].rstrip(","))
    return goals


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


def main():
    for signum in SIGNALS:
        signal.signal(signum, stop)
    good = SOURCE.read_text()
    for name, old, new, _ in BUGS:
        if good.count(old) != 1:
            sys.exit(f"break_it: the text for '{name}' is not in src/main.rt exactly once; update tools/break_it.py")
    wrong = 0
    try:
        for name, old, new, expected in BUGS:
            SOURCE.write_text(good.replace(old, new))
            label, as_expected = verdict(*build(), expected)
            wrong += not as_expected
            print(f"{label:<12} {'' if as_expected else '(UNEXPECTED) '}{name}", flush=True)
    finally:
        # Nothing may stop the restore half way. The rebuild can be interrupted again.
        for signum in SIGNALS:
            signal.signal(signum, signal.SIG_IGN)
        SOURCE.write_text(good)
        for signum in SIGNALS:
            signal.signal(signum, stop)
        try:
            code, _ = build()
        except KeyboardInterrupt:
            code = None
        if code != 0:
            print("break_it: src/main.rt is restored, but the unchanged program was not built again"
                  " (the build was interrupted or failed); run `bazel build //:ring`", file=sys.stderr, flush=True)
    if code != 0:
        sys.exit(1)
    print(f"{len(BUGS) - wrong} of {len(BUGS)} as expected; src/main.rt restored and built again")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print("break_it: interrupted", file=sys.stderr)
        sys.exit(130)
