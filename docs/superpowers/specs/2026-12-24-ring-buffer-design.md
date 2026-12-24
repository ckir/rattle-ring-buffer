# First Rattle project: a verified ring buffer

Date: 2026-12-24. Status: approved by the owner on 2026-12-24 and built. The code it describes is at
the tag `lengths-only`; `2026-12-24-ring-contents-design.md` beside this file is the design that followed.

This is the design as it was approved. The code has moved on since, mainly in how it is checked: see
`README.md` for what the repository holds now, and `docs/accepted-boundaries.md` for what is left out.

## Intent

A first project in Rattle that can be finished in one or two sessions and shows what Rattle proves that
Rust does not. The owner chose a ring buffer with one handwritten loop proof.

## Goals

- A verified binary: `bazel build` exits 0 for a `rattle_binary`, so the result is a whole verified
  program and not only a library (`rattle/docs/THREAT_MODEL.md:57`).
- The buffer's type invariant is proved for every operation.
- Every function is `#[total]`: no panic, no overflow, no out-of-bounds index, and it terminates.
- One function with a loop whose invariant and proof the owner writes by hand.
- A break-it check: change the code so a contract is false and see the build refuse it.
- The built program is run and its exit code checked. A verdict alone does not show that a program
  makes progress (`rattle/docs/THREAT_MODEL.md:15`).

## Non-goals

- Generic element type, heap allocation, `Vec`, or anything from `std`. The crate depends on `core` only
  (`rattle/bazel/rules.bzl:393` adds it by default), which avoids proving `std` on this machine.
- IO. `main` prints nothing; a total program cannot read or write.
- Threads, floats, raw pointers, iterator chains.
- A linear "receipt" token (agy suggested it; left out to keep the first project small).

## Anti-goals

- Getting a pass by weakening a contract, adding a `requires` that this design does not name,
  `proved = False`, `unproved` or axioms.
- Copying the filter and search functions that the Rattle skill already works out.

## Constraints

- The compiler is the installed binary, linked at `rattle-src/rattle/build/rattle` (git-ignored there).
  The source tree is at commit `3237c1496`. The compiler has the hashes of that tree's logic built in,
  so updating either one without the other can make every build fail at the logic check.
- The project is its own Bazel module in this folder, pointing at `rattle-src/rattle` with
  `local_path_override`, as `rattle/tests/outside` does. Bazel 9.3.1.
- The first build proves `core`, which took more than seven minutes on the machine used and happens
  once per Bazel workspace, so this project pays it again on its own first build even though the
  smoke test already did. Later builds took about 10 seconds.
- `rattle-src/rattle/build/rattle` is a link to the installed compiler. Cleaning the Rattle checkout
  with `git clean -fdx` removes it, and it then has to be made again.

## Approaches considered

1. **A proven library of list functions** (filter, search, sum, maximum). Dropped: a library alone is not
   a verified program, and two of the four are the skill's own worked example.
2. **A ring buffer proved entirely by the automatic tactic** (agy's pick). Shows invariants, totality and
   linearity with no handwritten proof. Trade-off: the owner never writes a loop invariant, which is the
   part of Rattle that takes practice.
3. **A ring buffer plus one handwritten loop proof** (chosen by the owner). Same as 2, with one loop
   function added. Costs one more proof file and some runs of the proof loop.

A safe-only program in the Rust dialect was also considered and dropped, because it shows only memory
safety.

## Design

### What the owner decided

- A ring buffer, as a verified binary.
- One function with a loop and a handwritten invariant.
- The installed compiler is linked into the source tree.

### Calls made by Claude (open to correction)

- **Shape**: `struct Ring { slots: [u32; 8], head: usize, len: usize }` with a ghost invariant
  `head < 8 × len ≤ 8`. It derives `Drop`. The crate starts with `#![targets("x86_64-linux")]`.
- **Model**: contracts cannot name a private field, so `Ring` gets a model, and in this first pass the
  model is its length: `ghost Value = { ℕ }` and `λ slots head len. len`, in the way
  `rattle/docs/GUIDE.md:114-135` does for `Even`. A contract then reads `self.new ≡ self.old + 1`.
  The guide imports `std::marker::Model`; this crate has no `std`, so it imports
  `core::marker::Model`, as `rattle/tests/programs/separate/a/src/lib.rt:6` does.
- **Operations**:
  - `new()` returns an empty buffer: `len` is 0.
  - `push(&mut self, value) -> bool` adds at the back and returns `true`; when the buffer is full it
    changes nothing and returns `false`. Rejecting was chosen over overwriting the oldest item because
    its contract is simpler to state.
  - `pop(&mut self) -> Option<u32>` removes from the front; `None` when empty.
  - `len(&self) -> usize`.
- **Contracts in the first pass** cover every case of the result and of the new length, in both
  directions, so that a `push` that always refuses or a `pop` that always returns `None` does not
  verify:
  - `new`: `result ≡ 0`.
  - `len`: `result ≡ self.now`.
  - `push`: if `self.old < 8` then `result ≡ true` and `self.new ≡ self.old + 1`; if `self.old ≡ 8`
    then `result ≡ false` and `self.new ≡ self.old`.
  - `pop`: if `self.old ≡ 0` then `result ≡ None` and `self.new ≡ self.old`; if `self.old > 0` then
    `result ≢ None` and `self.new + 1 ≡ self.old`.

  These are expected to be closed by the automatic tactic; that is unmeasured, so some may need a short
  proof.
- **Known limit of the first pass**: with length as the model, no contract says *which* value `pop`
  returns or where `push` stores it. A buffer that returned the wrong slot would still verify. The
  stretch goal below closes this; the first pass says so instead of hiding it.
- **The loop function**: `sum(items: &[u32; 8]) -> u64`, a `for` loop over the array, with the contract
  `result ≡ specs.sum items.now` where `specs.sum` recurs on the list. The owner writes the invariant in
  `proofs/Invariants.antt` and any lemma it needs. The argument is a fixed array of 8 because a sum over
  a slice of any length can overflow a `u64`, and that could only be proved with a `requires`. With 8
  items the total is below `8 * 2 ^ 32`, and the invariant has to carry that bound, which is the
  interesting part. The library has the iterator for `&[T; N]`
  (`rattle/library/core/src/array/iter.rt:12`); whether its proof goes through here is unmeasured. If it
  does not, the one `requires` this design allows is the fallback: a slice argument with
  `requires { length items.now ≤ 8 }`.
- **What "handwritten" means for `sum`**: the loop invariant in `proofs/Invariants.antt` is always
  written by hand. If the automatic tactic then closes every remaining goal, that is a fine outcome and
  is reported as such; no extra proof is invented to look like more work.
- **`sum` is a function on its own**: it does not sum the buffer's contents, because the slots outside
  the live window hold stale values and the first-pass model does not describe contents. `main` calls
  it on a local array.
- **`main`** is `#[total] fn main() -> u8` with an `ensures` on the result, as in
  `rattle/tests/programs/separate/c/src/main.rt:42`. It has no loop, so `sum` stays the only function
  with one: it makes a `Ring`, pushes three values, pops once, takes `len()` (which the contracts fix
  at 2), calls `sum` on the local array `[1, 2, 3, 4, 0, 0, 0, 0]` (which the spec fixes at 10), and
  returns the two added together. Its contract is `result ≡ 12`. The body returns that computed
  expression and never a literal. The value does not depend on what `pop` returns, which the first pass
  does not specify.
- **What `main`'s contract cannot do**: a contract on `main` constrains only the exit status, so a
  `main` that ignored the buffer and returned `12` would also verify. No clause can rule that out. The
  break-it check covers it instead: with one `push` removed from `main`, the build has to fail.
- **Layout**: one Bazel module with one package at the repository root: `MODULE.bazel` (with
  `local_path_override` to the Rattle checkout), `.bazelversion` (`9.3.1`), `BUILD.bazel` (one
  `rattle_binary`, no `deps`), `src/main.rt`, `specs/Lib.antt`, `proofs/Lib.antt` and
  `proofs/Invariants.antt`. The smoke test built with exactly these root files and no `.bazelrc`.
- **Working loop**: `bazel run //:NAME.dev`, with `-- --only PREFIX` for one function, rechecks only what
  changed and prints the open goals (`rattle/docs/GUIDE.md:32`). `bazel build` is the final check.

### Order of work

1. Smoke test: done on 2026-12-24. A 10-line `core`-only binary with one contract built with a
   verdict and ran with exit code 0, and a deliberately false contract was refused by the build.
2. The buffer with its invariant and first-pass contracts.
3. The `sum` function and its handwritten proof.
4. The break-it check. Each of these bugs is put in alone, the build has to refuse it, and it is then
   reverted: `push` without the full check; `pop` that does not lower `len`; `head` advanced without
   wrapping at 8; `push` that always returns `false`; `sum` starting from 1; `main` with one `push`
   removed. A bug that the build
   accepts is a finding about the contracts, and is reported, not hidden. If a contract is changed
   because of one, all the bugs are tried again.
5. After the last revert: `git status` is clean, `bazel build` exits 0, and the program is run and
   returns the value its contract names.

### Stretch goal, not part of this design

Give `Ring` a model (the list of its contents, oldest first) and state `push` as
`self.new ≡ self.old ++ [ value ]`. This needs reasoning about indices modulo 8 and is a good second
project.

## Left to the builder

- The exact wording of each contract and the names of goals, which the compiler prints.

## Stand-downs

None. Review rounds 1 and 2 (own panel plus agy) raised no finding that was discarded below the floor. One
finding was rejected by measurement: that a module outside Rattle's tree might fail to fetch its
toolchain; the smoke test built from such a module.
