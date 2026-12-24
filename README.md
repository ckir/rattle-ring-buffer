# rattle-ring-buffer

A small, verified ring buffer: a first project in [Rattle](https://github.com/anthropics/rattle), a
Rust-like language where the compiler asks for a proof wherever the type system can't show that code is
correct.

## What is proved

`bazel build //:ring` passes only if every proof checks. For this program that means:

- **The buffer's invariant** (`head < 8` and `len ≤ 8`) holds after every operation.
- **Every function is total**: no panic, no arithmetic overflow, no out-of-bounds index, and it ends.
- **`push`** adds one to the length and returns `true` when there is room, and changes nothing and
  returns `false` when the buffer is full.
- **`pop`** returns `None` and changes nothing when the buffer is empty, and otherwise returns a value
  and takes one off the length.
- **`sum`** returns the mathematical total of its eight items, as defined in `specs/Lib.antt`.
- **`main`** exits with status 12: a length of 2 plus a total of 10.

Only one proof is written by hand: the loop invariant for `sum`, in `proofs/Invariants.antt`. Rattle's
automatic tactic closes every other goal.

## What is not proved

Contracts see a `Ring` as its length only. So nothing says *which* value `pop` returns or where `push`
stores it: a `pop` that read the wrong slot would still verify. Modelling the contents as a list is
the planned next step.

## Building

You need Bazel 9.3.1 and a checkout of [Rattle](https://github.com/anthropics/rattle) at
`../rattle-src`, with its compiler at `../rattle-src/rattle/build/rattle`. This project was built
against Rattle commit `3237c1496`.

```sh
bazel build //:ring     # compiles and verifies; the first run also proves Rattle's core library
./bazel-bin/ring; echo $?    # prints 12
bazel run //:ring.dev   # quick recheck while editing; prints any open goals
```

## The break-it check

`python3 tools/break_it.py` puts one bug at a time into `src/main.rt` and builds. Eight bugs are
refused by the build. A ninth, the wrong-slot `pop` described above, is accepted, which is the known
limit shown on purpose.

## Layout

- `src/main.rt`: the code and its contracts.
- `specs/Lib.antt`: the definition of `sum` that the contract refers to.
- `proofs/Invariants.antt`: the loop invariant for `sum`.
- `proofs/Lib.antt`: names the automatic tactic.
- `docs/superpowers/specs/`: the design.

## License

Apache-2.0. See [LICENSE](LICENSE).
