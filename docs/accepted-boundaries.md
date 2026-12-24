# Accepted boundaries

Behaviour that the checks deliberately do not cover, each with what stands in for a check. An entry
is removed when it is closed. Before relying on an entry, confirm that its compensation still exists.

## `main` could ignore the buffer and return its status directly

A contract on `main` constrains only the exit status.

- Compensation: the entries `main with one push removed`, `main pushes in another order`,
  `main without its pop` and `main sums other items` in `tools/break_it.py`.

## The break-it check cannot clean up after SIGKILL or a power cut

- Compensation: the docstring of `tools/break_it.py` gives the recovery command
  (`git checkout -- src/main.rt specs/Lib.antt proofs/`, then build again). Entries change only
  those two files, `proofs/Walk.antt` and `proofs/Lib.antt`.

## Wrong changes to the build files are not tried, and to proofs only six

The break-it check changes `src/main.rt` and `specs/Lib.antt`, and it takes each handwritten lemma
away in six ways (out of its rule set in `proofs/Lib.antt`; the recursive call out of each
induction in `proofs/Walk.antt`). It tries no other change to `proofs/`, and none to `BUILD.bazel`
or `MODULE.bazel`.

- Compensation: a wrong proof of a goal fails the build by itself. The two proof files that state
  extra claims, `proofs/Examples.antt` and `proofs/Guarantee.antt`, are guarded by the `spec:` entries
  and the entry `contract: main may exit with less`: with every claim of a file taken out, its
  entries are no longer refused for that reason and the check fails. A single example taken out can
  go unnoticed (below). Nothing guards the two build files beyond the build itself.

## The check shows each lemma is needed, not that nothing else is unneeded

The six `lemma:` entries fail the check if a lemma, or the recursive call of an induction, stops
being needed. Something added to a rule set or to a proof that the build does not need would go
unnoticed.

- Compensation: each part of the three proofs, and each lemma in the three rule sets, was taken out
  by hand once, on 2026-12-24, and the build failed each time. One thing is known to be unneeded and
  is kept: `auto`, Rattle's standard list of library facts, in the rule sets. The files are short
  enough to read.

## The definitions in `specs/Lib.antt` are checked by examples only

- Compensation: five examples in `proofs/Examples.antt`, and five `spec:` entries that each have to
  break one. On every buffer the invariant allows, the contracts of `len` and `pop` also fix what
  `walk` has to be. A single example could be deleted by hand without the check noticing; the file is
  short enough to read.

## The lemmas are needed only because the tactic stops at 8

The automatic tactic's main step, `grind`, tries every case of a number known to be at most 8
(`antt/crates/antt-tactics/src/grind/returns.rs:38` in Rattle at `3237c1496`; its other step has a
limit of 256 and did not close these goals at sixteen, measured). The buffer has sixteen
slots, so `len`, `push` and `pop` need the lemmas in `proofs/Walk.antt`. A newer Rattle that tries
more cases would prove them without. `walk_length` and `walk_push` are written for 16; another
capacity needs them with another number.

- Compensation: the six `lemma:` entries. If the build ever accepts the program without a lemma, the
  check fails and says which.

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

The model states no fact of every buffer, such as "at most 16 values". `len` and `push` say it in a
clause; `pop` needs no bound, since its two cases cover every length.

- Compensation: the helper `push_is_one_of_two_cases`, and two entries on the clause `fits`.
