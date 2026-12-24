#!/usr/bin/env python3
"""The break-it check: puts one bug at a time into src/main.rt and builds.

Every bug has to be refused by the build, except the one marked as the known
limit, which shows what the contracts do not say yet. The file is restored
after each bug. Run it from anywhere: python3 tools/break_it.py
"""
import pathlib
import subprocess
import sys

root = pathlib.Path(__file__).resolve().parent.parent
p = root / "src" / "main.rt"
good = p.read_text()
M=[("push without the full check","        if self.len == 8 {\n            return false;\n        }\n",""),
("pop that keeps len","        self.len -= 1;\n",""),
("head advanced without wrapping","        self.head = (self.head + 1) % 8;\n","        self.head = self.head + 1;\n"),
("push index without wrapping","self.slots[(self.head + self.len) % 8] = value;","self.slots[self.head + self.len] = value;"),
("push always false","        self.slots[(self.head + self.len) % 8] = value;\n        self.len += 1;\n        true\n","        false\n"),
("sum starting from 1","let mut total: u64 = 0;","let mut total: u64 = 1;"),
("main with one push removed","    ring.push(7);\n",""),
("pop reads the wrong slot (known limit: expected to be accepted)","let value = self.slots[self.head];","let value = self.slots[0];"),
("pop always None","        let value = self.slots[self.head];\n        self.head = (self.head + 1) % 8;\n        self.len -= 1;\n        Some(value)\n","        None\n"),
]

wrong = 0
try:
    for name, a, b in M:
        assert good.count(a) == 1, name
        p.write_text(good.replace(a, b))
        r = subprocess.run(["bazel", "build", "//:ring"], cwd=root, capture_output=True, text=True)
        refused = r.returncode != 0
        expected = "known limit" not in name
        if refused != expected:
            wrong += 1
        print(f"{'REFUSED ' if refused else 'ACCEPTED'} {'' if refused == expected else '(UNEXPECTED) '}{name}")
finally:
    p.write_text(good)
sys.exit(1 if wrong else 0)
