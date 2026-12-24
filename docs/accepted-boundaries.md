# Accepted boundaries

Behaviour that the checks deliberately do not cover, each with what stands in for a check. An entry
is removed when it is closed. Before relying on an entry, confirm that its compensation still exists.

## `main` could ignore the buffer and return its status directly

A contract on `main` constrains only the exit status.

- Compensation: the entries `main with one push removed`, `main pushes in another order`,
  `main without its pop` and `main sums other items` in `tools/break_it.py`.

## The break-it check cannot clean up after SIGKILL or a power cut

- Compensation: the docstring of `tools/break_it.py` gives the recovery command
  (`git checkout -- src/main.rt specs/Lib.antt`, then build again). These are the only two files an
  entry changes.

## Wrong changes to the build files and to proofs are not tried

The break-it check changes `src/main.rt` and `specs/Lib.antt`. It tries no wrong change to
`BUILD.bazel`, `MODULE.bazel` or `proofs/`.

- Compensation: a wrong proof of a goal fails the build by itself. The two proof files that state
  extra claims, `proofs/Examples.antt` and `proofs/Guarantee.antt`, are guarded by the `spec:` entries
  and the entry `contract: main may exit with less`: with every claim of a file taken out, its
  entries are no longer refused for that reason and the check fails. A single example taken out can
  go unnoticed (below). Nothing guards the two build files beyond the build itself.

## The definitions in `specs/Lib.antt` are checked by examples only

- Compensation: five examples in `proofs/Examples.antt`, and five `spec:` entries that each have to
  break one. On every buffer the invariant allows, the contracts of `len` and `pop` also fix what
  `walk` has to be. A single example could be deleted by hand without the check noticing; the file is
  short enough to read.

## The proofs rely on a capacity of at most 8

The automatic tactic tries every case of a number known to be at most 8
(`antt/crates/antt-tactics/src/grind/returns.rs:38` in Rattle at `3237c1496`). With a larger buffer, or
a newer Rattle that lowers that number, `len`, `push` and `pop` are expected to need lemmas. No
other capacity was tried.

- Compensation: none needed while the build passes; `README.md` says so. Decided by the owner on
  2026-12-24: no handwritten lemma here, and a proof by induction is left for a later project.

## An empty `pop` could move the front

- Compensation: none needed. No contract can see it, since an empty buffer holds nothing wherever its
  front is. The entry `not observable: an empty pop moves head` fails the check if the build ever
  stops accepting it.

## Four clauses of the helpers are never shown to catch anything

The helpers at the end of `src/main.rt` restate each contract. For four clauses (`fresh`, the `same`
clause of `length_of`, the contents in the `room` clause of `pushes`, and the result in the `some`
clause of `pops`) every entry that weakens the contract is refused by `main` instead, since `main`
relies on the same promise. So if one of those four helper clauses were weakened or deleted, the
check would still pass.

- Compensation: `main` catches those weakenings itself, and the entries say so (`("main", "returns")`).
  The helper clauses are a second guard that would matter only if `main` stopped using the promise.

## Callers learn the bound of the buffer only from `len` and `push`

The model states no fact of every buffer, such as "at most 8 values". `len` and `push` say it in a
clause; `pop` needs no bound, since its two cases cover every length.

- Compensation: the helper `push_is_one_of_two_cases`, and two entries on the clause `fits`.
