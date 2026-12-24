# rattle-ring-buffer

A small, verified ring buffer in [Rattle](https://github.com/anthropics/rattle), a Rust-like language
where the compiler asks for a proof wherever the type system can't show that code is correct. Its
contracts say what the buffer holds and in what order.

This is its third version: sixteen slots, which the build accepts only with three short proofs
written by hand, two of them by induction. The second version, with eight slots and no such proof,
is at the tag [`capacity-8`](https://github.com/ckir/rattle-ring-buffer/tree/capacity-8). The first,
whose contracts knew only the buffer's length, is at the tag
[`lengths-only`](https://github.com/ckir/rattle-ring-buffer/tree/lengths-only).

## What is proved

`bazel build //:ring` passes only if every proof checks. Contracts see the buffer as the list of its
values, front first. For this program that means:

- **The buffer's invariant** (`head < 16` and `len ≤ 16`) holds after every operation.
- **Every function is total**: no panic, no arithmetic overflow, no out-of-bounds index, and it ends.
- **`new`** gives an empty buffer.
- **`push`**, when there is room, returns `true` and the buffer holds what it held with the value added
  at the back. When the buffer is full it returns `false` and the buffer holds what it held. It also
  says that the buffer held at most 16 values, so a caller who knows nothing of the buffer still gets
  one of these two cases.
- **`pop`**, when the buffer holds something, returns its first value and the buffer holds the rest.
  When it is empty it returns `None` and the buffer stays empty.
- **`len`** returns how many values the buffer holds, which is at most 16.
- **`sum`** returns the mathematical total of its eight items, as defined in `specs/Lib.antt`.
- **`main`** exits with status 17: it pushes 5, 6 and 7, pops the first (5), and adds the length that
  is left (2) and a total of 10.

What "the list of its values" means is defined in `specs/Lib.antt`: the slot at the front, then the
walk from the next slot, wrapping after the sixteenth.

## The proofs written by hand

Rattle's automatic tactic closes most goals by itself. Four proofs are written by hand:

- **The loop invariant for `sum`**, in `proofs/Invariants.antt`: what is true each time round the
  loop.
- **`walk_length`**, by induction: a walk of `n` slots gives `n` values. `len` needs it, and so does
  everything that speaks of the buffer's length.
- **`walk_push`**, by induction: writing the slot just past the values held gives the same values
  with the new one at the back. `push` needs it.
- **`walk_first`**, by cases: the first value of a walk is what the slot at the front holds. `pop`
  needs it.

The last three are in `proofs/Walk.antt`, and three lines in `proofs/Lib.antt` hand them to the
functions that need them. `docs/proofs-explained.md` goes through each line by line, for a reader
new to Rattle.

With eight slots none of the three was needed. The tactic tries every case of a number known to be
at most 8, so it could follow a walk to its end. At sixteen it no longer does, and a fact about a
walk of any length takes an argument by induction: prove it for a walk of nothing, then for one more
value, assuming it for one fewer.

Three more things are checked by the same build and are not part of the program:

- At the end of `src/main.rt`, a helper for each function but `main` restates its contract in full and only calls
  it. If a contract is weakened for any input, the helper's own contract no longer follows and the
  build fails. Three test functions use the buffer at its edges and check the order: filled to 16 and
  pushed once more, emptied and popped once more, and three values in and out.
- `proofs/Examples.antt` holds worked examples of the two definitions in `specs/Lib.antt`, such as a
  walk that wraps. A definition changed so that an example is no longer true fails the build.
- `proofs/Guarantee.antt` states what the build claims for `main`: no input or output, exit status
  17, no panic, and it ends. If `main` loses any of that, the build fails.

The line `#![total]` at the top of `src/main.rt` makes every function total: none panics, and
each returns.

## What is not proved

- Nothing is said about `head` on its own, beyond the invariant that it stays below 16. An empty
  buffer holds nothing wherever its front is, so a `pop` on an empty buffer that moved the front would
  verify. No caller could tell the difference.
- The definitions in `specs/Lib.antt` are checked against five examples, not proved right in general.
  They are short enough to read.
- The capacity and the element type are fixed: sixteen values of `u32`. The three lemmas are
  written for 16; another capacity needs them with another number.

## Building

You need Bazel 9.3.1 and a checkout of [Rattle](https://github.com/anthropics/rattle) at
`../rattle-src`, with its compiler at `../rattle-src/rattle/build/rattle`. This project was built
against Rattle commit `3237c1496`. The program targets x86_64 Linux only.

```sh
bazel build //:ring     # compiles and verifies; the first run also proves Rattle's core library
./bazel-bin/ring; echo $?    # prints 17
bazel run //:ring.dev   # quick recheck while editing; prints any open goals
bazel run //:ring.tests.dev   # the same for the test functions
```

## The break-it check

`python3 tools/break_it.py` puts one wrong change at a time into the program and builds. There are 72.

- Forty are bugs in the code of `src/main.rt`, such as a `pop` that reads the wrong slot or a `push`
  that stores at the front. The contracts have to refuse each, with an open goal listed under the
  function it breaks and named after the clause it breaks. Eleven of them make a function panic or
  never return.
- Nineteen are weakened contracts of the buffer and of `sum`, such as a `push` that promises only the
  new length. The helpers that restate the contracts have to refuse each, or `main` where it relies
  on the contract itself.
- One weakens the contract of `main`. Only `proofs/Guarantee.antt` can refuse it, and has to.
- Five are wrong definitions in `specs/Lib.antt`. The build has to report an error in
  `proofs/Examples.antt` for each.
- Six take a lemma away. Four take one out of the line in `proofs/Lib.antt` that hands it to a
  function, and a goal of that function has to open. Two take the recursive call out of a proof by
  induction, and the build has to report an error on that line of `proofs/Walk.antt`. If the build
  ever accepted one, that lemma or that induction would no longer be needed.
- One is the change from "What is not proved" that no caller can see. The build accepts it, and the
  check fails if that ever changes, so this README can't drift from the contracts unnoticed.

The `main` contract and the wrong definitions also guard the files they rely on: with the claim or
the examples taken out, the build still passes, but these changes are then no longer refused, and the
check fails.

A build that fails for another reason, such as a syntax error, does not count as a refusal. When a
change does not go as expected, the check prints what the build said.

Total means that a function returns and that it doesn't panic. Every function has a bug that makes it
panic, and every one but `sum` has a bug that makes it never return; that `sum` returns is guarded by
`main`, which calls it. Each of these is refused only while the function still has to keep that half,
so together they guard the line `#![total]` and catch a function that is let off either half.

Each changed file is put back before the next change is tried, and the unchanged program is built
again at the end, also if the check is interrupted.

`python3 tools/test_break_it.py` tests the check itself in a few seconds, without a compiler: how it
reads the compiler's output (against three real refusals kept in `tools/`), how it judges
each change, its exit status, and its clean-up when it is interrupted, for which it runs the script
against a stand-in for `bazel`.

## Layout

- `src/main.rt`: the code and its contracts.
- `specs/Lib.antt`: the definitions the contracts refer to, `walk` and `sum`.
- `proofs/Invariants.antt`: the loop invariant for `sum`.
- `proofs/Walk.antt`: the three lemmas about `walk`.
- `proofs/Lib.antt`: names the automatic tactic, and which lemmas each function is given.
- `proofs/Examples.antt`: worked examples of the definitions.
- `proofs/Guarantee.antt`: what the build claims for `main`.
- `tools/break_it.py`: the break-it check, with its own tests in `tools/test_break_it.py`.
- `docs/proofs-explained.md`: the handwritten proofs, line by line.
- `docs/superpowers/specs/`: the three designs. `docs/accepted-boundaries.md`: what the checks leave out.

## License

Apache-2.0. See [LICENSE](LICENSE).
