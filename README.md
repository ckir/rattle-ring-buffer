# rattle-ring-buffer

A small, verified ring buffer: a first project in [Rattle](https://github.com/anthropics/rattle), a
Rust-like language where the compiler asks for a proof wherever the type system can't show that code is
correct.

## Status

Design stage. There is no code yet. The draft design is in
[docs/superpowers/specs/2026-12-24-ring-buffer-design.md](docs/superpowers/specs/2026-12-24-ring-buffer-design.md).

## What it will be

- A fixed-size ring buffer of eight `u32` values, with `push`, `pop` and `len`.
- A type invariant on the buffer (`head < 8` and `len ≤ 8`), proved for every operation.
- Every function total: no panic, no overflow, no out-of-bounds index, and it terminates.
- One function with a loop, `sum`, whose invariant and proof are written by hand.
- A whole verified program, not only a library: the build passes only if every proof checks.

## What it will not be

The first version proves facts about the buffer's length, and does not yet say which value `pop`
returns. Modelling the buffer's contents as a list is the planned next step.

## Building

Nothing to build yet. The project will be its own Bazel module that points at a local checkout of
Rattle, and `bazel build` will both compile and verify it.

## License

Apache-2.0. See [LICENSE](LICENSE).
