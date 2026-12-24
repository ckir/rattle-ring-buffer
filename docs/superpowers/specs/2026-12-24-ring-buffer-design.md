# First Rattle project: a verified ring buffer

Date: 2026-12-24. Status: draft, waiting for the owner's approval.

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

## Non-goals

- Generic element type, heap allocation, `Vec`, or anything from `std`. The crate depends on `core` only
  (`rattle/bazel/rules.bzl:393` adds it by default), which avoids proving `std` on this machine.
- IO. `main` prints nothing; a total program cannot read or write.
- Threads, floats, raw pointers, iterator chains.
- A linear "receipt" token (agy suggested it; left out to keep the first project small).

## Anti-goals

- Getting a pass by weakening a contract, adding a `requires`, `proved = False`, `unproved` or axioms.
- Copying the filter and search functions that the Rattle skill already works out.

## Constraints

- The compiler is the installed binary, linked at `rattle-src/rattle/build/rattle` (git-ignored there).
  The source tree is at commit `3237c1496`. The compiler has the hashes of that tree's logic built in,
  so updating either one without the other can make every build fail at the logic check.
- The project is its own Bazel module in this folder, pointing at `rattle-src/rattle` with
  `local_path_override`, as `rattle/tests/outside` does. Bazel 9.3.1.
- 8 cores and about 11 GiB of memory available. The first build proves `core`, which takes more than
  six minutes here; later builds reuse it.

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
- **Operations**:
  - `new()` returns an empty buffer: `len` is 0.
  - `push(&mut self, value) -> bool` adds at the back and returns `true`; when the buffer is full it
    changes nothing and returns `false`. Rejecting was chosen over overwriting the oldest item because
    its contract is simpler to state.
  - `pop(&mut self) -> Option<u32>` removes from the front; `None` when empty.
  - `len(&self) -> usize`.
- **Contracts in the first pass** speak about `len` and the returned flag or option: for example, a
  successful `push` makes the new length the old one plus 1, and a `pop` on an empty buffer returns
  `None` and changes nothing. These are expected to be closed by the automatic tactic; that is
  unmeasured, so some may need a short proof.
- **Known limit of the first pass**: with length as the model, no contract says *which* value `pop`
  returns or where `push` stores it. A buffer that returned the wrong slot would still verify. The
  stretch goal below closes this; the first pass says so instead of hiding it.
- **The loop function**: `sum(items: &[u32; 8]) -> u64`, a `for` loop over the array, with the contract
  `result ≡ specs.sum items.now` where `specs.sum` recurs on the list. The owner writes the invariant in
  `proofs/Invariants.antt` and any lemma it needs. The argument is a fixed array of 8 because a sum over
  a slice of any length can overflow a `u64`, and that could only be proved with a `requires`. With 8
  items the total is below `8 * 2 ^ 32`, and the invariant has to carry that bound, which is the
  interesting part. If the compiler does not accept a `for` over `&[u32; 8]`, the fallback is a slice
  with `requires { length items.now ≤ 8 }`, written up front as part of the design.
- **`sum` is a function on its own**: it does not sum the buffer's contents, because the slots outside
  the live window hold stale values and the first-pass model does not describe contents. `main` calls
  it on a local array.
- **`main`** is `fn main() -> u8` with an `ensures` on the result, as in
  `rattle/tests/programs/allowing/frugal/src/main.rt:13`. It builds a buffer, pushes and pops a few
  values, calls `sum`, and is `#[total]`, so the whole program has something to prove.
- **Layout**: one Bazel package with `src/main.rt`, `specs/Lib.antt`, `proofs/Lib.antt` and
  `proofs/Invariants.antt`.

### Order of work

1. Smoke test: a 10-line `core`-only binary builds with a verdict (in progress in the scratchpad). If
   it fails, work stops and the failure goes back to the owner before any project code is written.
2. The buffer with its invariant and first-pass contracts.
3. The `sum` function and its handwritten proof.
4. The break-it check. Each of these bugs is put in alone, the build has to refuse it, and it is then
   reverted: `push` without the full check; `pop` that does not lower `len`; `head` advanced without
   wrapping at 8; `sum` starting from 1. A bug that the build accepts is a finding about the contracts,
   and is reported, not hidden.

### Stretch goal, not part of this design

Give `Ring` a model (the list of its contents, oldest first) and state `push` as
`self.new ≡ self.old ++ [ value ]`. This needs reasoning about indices modulo 8 and is a good second
project.

## Left to the builder

- The exact wording of each contract and the names of goals, which the compiler prints.
- Whether `sum` takes the buffer's slots or any slice (any slice is assumed above).
- Whether this folder becomes a git repository. It is not one today, so this file is not committed.
