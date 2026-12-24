# Capstone review ledger

One row per review of the committed code before a piece of work is called complete.

| Date | Range | Rounds | Verdict | Evidence |
|---|---|---|---|---|
| 2026-12-24 | `5920a09..04439e6` (reviewed sha `04439e6b94e7ad301d9c0e91031b8831a03f716e`) | 4 | GREEN, confirmed by the owner | Fold commits `667457b`, `dc5f1cc`, `7a58971`. Round 4 clean. 13 findings: 12 folded, 1 discarded below the floor (main's `as u8` holds only for its literal array: the cast is a proof goal, so a larger array fails the build). Measured at `04439e6`: build exit 0, program exit 12, `tools/break_it.py` 24 of 24, fresh clone built cold. |
| 2026-12-24 | `04439e6..3c50b2d` (reviewed sha `3c50b2de0988e030bb88b30b365d0baea3cfb31e`) | 4 (rounds 5 to 8) | GREEN, confirmed by the owner; the owner waived the six-round cap so that rounds ran until one was clean | Fold commits `2422ce3` (round 5: 5 findings), `da8b746` (round 6: 4), `3c50b2d` (round 7: 3); round 8 on `da8b746..3c50b2d` had none. The range is the code that closed the test audit's gaps (`8a2f726`, `a4adb23`). Every finding was applied and run before it was folded. Discarded below the floor: the text check for opt-outs can be fooled or fail falsely (the entries are the guard); the docstring's reason why `sum` has no never-returns entry is imprecise. Not examined by any round: wrong changes to `specs/`, `proofs/`, `BUILD.bazel`, `MODULE.bazel` (see `docs/accepted-boundaries.md`). |
