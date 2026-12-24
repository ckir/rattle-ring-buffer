# Test audit ledger

One row per audit of the test suite, newest at the bottom. This is a record, not a proof. A `|`
inside a cell is written as `\|`.

| Date | Range | Rounds | Verdict | Evidence |
|---|---|---|---|---|
| 2026-12-24 | `5920a09..8a2f726` (range end `8a2f726d61aff6e2b1e68d623e980b21cb98e441`) | 1 | GAPS FOUND, all 8 folded | Fold commit `8a2f726`. Each claimed gap was applied and run against the whole suite first: 5 source-level gaps left the build, the exit status 12 and 24 of 24 passing; 3 were in the check's own logic. After the fold: `tools/break_it.py` 34 of 34, `tools/test_break_it.py` 24 tests, each of 12 mutants of the check turned a test red, and `bazel-bin/ring` has the same sha256 as the build the code review covered, so no second code review was owed. The owner scoped it: close all verified gaps. |
| 2026-12-24 | `5920a09..3c50b2d` (range end `3c50b2de0988e030bb88b30b365d0baea3cfb31e`) | 1 audit, then 4 code review rounds on its folds | GAPS FOUND, all 8 folded | This row replaces the one above, which was written before the script's top level had tests. Fold commits `8a2f726`, `a4adb23`, then `2422ce3`, `da8b746`, `3c50b2d` from the code review of those folds (see `docs/agy-capstone-ledger.md`). At the range end: `tools/break_it.py` 48 of 48, `tools/test_break_it.py` 42 tests, `bazel-bin/ring` byte for byte the build that rounds 1 to 4 reviewed. No gap was deferred. |
| 2026-12-24 | `9e9b96a..9ce5d37` (range end `9ce5d37ff89051cf304783af1cf83e1f58c6ded2`) | 0 | WAIVED by the owner on 2026-12-24 (agy was out of quota) | No audit by agy. What stands in: each new part of `tools/break_it.py` was broken on purpose and a script test failed (three such changes found by the whole-branch review still pass: the `old == new` check, `re.escape`, and four helper clauses listed in `docs/accepted-boundaries.md`); the 66 entries are the tests of the contracts. |
