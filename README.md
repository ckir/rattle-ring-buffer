# rattle-ring-buffer

A small, verified ring buffer: a first project in [Rattle](https://github.com/anthropics/rattle), a
Rust-like language where the compiler asks for a proof wherever the type system can't show that code is
correct.

## What is proved

`bazel build //:ring` passes only if every proof checks. For this program that means:

- **The buffer's invariant** (`head < 8` and `len ≤ 8`) holds after every operation.
- **Every function is total**: no panic, no arithmetic overflow, no out-of-bounds index, and it ends.
- **`push`** adds one to the length and returns `true` when there is room, and returns `false` and
  leaves the length as it was when the buffer is full.
- **`pop`** returns `None` and leaves the length as it was when the buffer is empty, and otherwise
  returns a value and takes one off the length.
- **`len`** returns the length, which is at most 8.
- **`sum`** returns the mathematical total of its eight items, as defined in `specs/Lib.antt`.
- **`main`** exits with status 12: a length of 2 plus a total of 10.

Only one proof is written by hand: the loop invariant for `sum`, in `proofs/Invariants.antt`. Rattle's
automatic tactic closes every other goal.

The end of `src/main.rt` holds what guards the contracts themselves, all proved by the same build and
left out of the program:

- A helper for each function restates its contract in full and only calls it. If a contract is
  weakened for any input, say to promise nothing about a push at a length of 7, the helper's own
  contract no longer follows and the build fails.
- Two test functions use the buffer at its edges: filled to 8 and pushed once more, emptied and
  popped once more.

The line `#![total]` at the top of `src/main.rt` makes every function total: none panics, and
each returns.

## What is not proved

Contracts see a `Ring` as its length only, so they say nothing about the slots or about where the
front is, beyond the invariant that the front stays below 8. Any operation could change the slots,
or move the front to another place below 8, and still verify. For example:

- a `pop` that returns the value of the wrong slot, or leaves the front where it was;
- a `push` that never stores its value, or that wipes the values already stored;
- a `push` on a full buffer, or a `pop` on an empty one, that changes the slots or the front.

The code does none of these, but that is checked by reading it and not by the build. Modelling the
contents as a list would close this, and is the planned next step.

## Building

You need Bazel 9.3.1 and a checkout of [Rattle](https://github.com/anthropics/rattle) at
`../rattle-src`, with its compiler at `../rattle-src/rattle/build/rattle`. This project was built
against Rattle commit `3237c1496`. The program targets x86_64 Linux only.

```sh
bazel build //:ring     # compiles and verifies; the first run also proves Rattle's core library
./bazel-bin/ring; echo $?    # prints 12
bazel run //:ring.dev   # quick recheck while editing; prints any open goals
bazel run //:ring.tests.dev   # the same for the test functions
```

## The break-it check

`python3 tools/break_it.py` puts one wrong change at a time into `src/main.rt` and builds.

- Thirty-two are bugs in the code. The contracts have to refuse each, with an open goal listed
  under the function it breaks and named after the clause it breaks. Eleven of them make a function
  panic or never return.
- Ten are weakened contracts. The helpers that restate the contracts have to refuse each, or `main`
  where it relies on the contract itself.
- Six are examples of "What is not proved". The build accepts them, and the check fails if that ever
  changes, so this README can't drift from the contracts unnoticed.

A build that fails for another reason, such as a syntax error, does not count as a refusal.

Total means that a function returns and that it doesn't panic. Every function has a bug that makes it
panic, and every one but `sum` has a bug that makes it never return; that `sum` returns is guarded by
`main`, which calls it. Each of these is refused only while the function still has to keep that half,
so together they guard the line `#![total]` and catch a function that is let off either half.

The source file is restored and the unchanged program is built again at the end, also if the check is
interrupted.

`python3 tools/test_break_it.py` tests the check itself in a few seconds, without a compiler: how it
reads the compiler's output (against a real refusal kept in `tools/real_refusal.txt`), how it judges
each change, its exit status, and its clean-up when it is interrupted, for which it runs the script
against a stand-in for `bazel`.

## Layout

- `src/main.rt`: the code and its contracts.
- `specs/Lib.antt`: the definition of `sum` that the contract refers to.
- `proofs/Invariants.antt`: the loop invariant for `sum`.
- `proofs/Lib.antt`: names the automatic tactic.
- `tools/break_it.py`: the break-it check, with its own tests in `tools/test_break_it.py`.
- `docs/superpowers/specs/`: the design.

## License

Apache-2.0. See [LICENSE](LICENSE).
