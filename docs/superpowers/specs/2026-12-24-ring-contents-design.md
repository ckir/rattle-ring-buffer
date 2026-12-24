# Second project: a ring buffer whose contracts know its contents

Date: 2026-12-24. Status: approved by the owner, then changed by one ruling during the build (below).

## Ruling during the build: no handwritten lemma

(The proof by induction came in the third version: `2026-12-24-ring-induction-design.md`.)

Building it showed that `push`'s goal needs no lemma. A rule set for `push` holding the library's facts
about lists, `(auto, elements)`, closes it; a lemma `walk_push` also proved with one tactic call and no
induction. The cause is the capacity: the tactic tries every length up to 8. The owner ruled: no lemma
in this project, and the proof by induction moves to a later project.

So these parts below no longer hold: the sentence of the intent about one proof by induction; goal 4;
the section "The one handwritten proof" and `proofs/Walk.antt`; the lemma in step 3 of the order of
work and the owner's reading of it; the two-session limit. Everything else stands.

## Intent

The first project proved a ring buffer of eight `u32` whose contracts see only its length. Nothing in it
says which value `pop` returns or where `push` stores one (`docs/accepted-boundaries.md`, "Buffer contents
are not specified"). This project closes that: the contracts see a `Ring` as the list of its values, front
first. It is the owner's second Rattle project, and learning is the point: one proof by induction, written
by hand and understood.

## Goals

1. `push` with room states `self.new ≡ self.old ++ [ value ]`. `pop` on a buffer that holds something
   returns its first value and leaves the rest. `len` is the length of the list.
2. `bazel build //:ring` exits 0 under `#![total]`, and the program is run and its exit status checked.
3. Of the six "known limit" entries in `tools/break_it.py`, five are refused by the build. The sixth,
   "an empty pop moves head", stays accepted and is explained (see Design, "The six known limits").
4. The owner can explain the one handwritten lemma line by line.
5. Wrong changes to `specs/Lib.antt` are tried by the break-it check and refused.
6. What the build claims for `main` is pinned in `proofs/Guarantee.antt`.

## Non-goals

- A capacity other than 8, or a generic one. See Constraints for why 8 matters.
- An element type other than `u32`.
- `std`, the heap, IO, threads, raw pointers.
- More operations (`push_front`, `pop_back`, `peek`, iteration).
- Trying wrong changes to the proofs of goals. A wrong proof of a goal fails the build by itself
  (`rattle/docs/THREAT_MODEL.md:3`). That does not cover the two files that state extra claims,
  `proofs/Examples.antt` and `proofs/Guarantee.antt`: those can be emptied or removed and the build
  still passes, so the break-it check guards them (see "The break-it check").
- A second package beside the first. The owner ruled: replace in place.

## Anti-goals

- A contract weakened, or a `requires` added, to get a proof through.
- `proved = False`, `unproved`, or `axioms`.
- A lemma the owner cannot explain, even if it checks.
- Calling "an empty pop moves head" refused by adding a contract about `head` that no caller can observe.

## Constraints

- Same repository and Bazel module as the first project, Bazel 9.3.1, Rattle commit `3237c1496`, core
  library only.
- The automatic proofs of `len` and `pop` depend on the capacity being at most 8. Rattle's tactic splits
  a number into cases when it is known to be no more than 8
  (`antt/crates/antt-tactics/src/grind/returns.rs:38`, `FEW`), which lets it unfold the walk below to its
  end. With a capacity of 9 or more those two would need lemmas of their own. The README has to say so.
- The first project's last commit, `36b530a`, gets the tag `lengths-only` before any file changes, so the
  first version stays one click away. The tag is made locally at the start and pushed together with the
  finished work, not before: a public tag is awkward to take back if the project stalls.

## Approaches

Measured with a probe in a scratch copy (both models written out with the contracts below, no lemmas):

- **A. Rotate, then take**: `take len (drop head slots ++ take head slots)`, the shape of Rattle's own
  deque (`rattle/library/std/specs/Collections/Ring.antt:22`). The build left two goals open: `push`
  with room, and `pop` with something in it.
- **B. Walk from the front** (chosen): a recursive definition. The build left one goal open: `push` with
  room. `len` and `pop` proved automatically; breaking `pop` (wrong slot, head not moved) or `len`
  (returns 0) was refused.
- Stating the order by index with the model left as a length: not possible, the model hides the fields
  from callers (`rattle/docs/GUIDE.md:139`).
- A layout that never wraps: gives up the ring.
- Reusing the lemmas of Rattle's deque: a library's `proofs/` cannot be imported
  (`skills/rattle/references/lemmas.md:158`).

Claude and agy first leaned to A. The probe changed that: B leaves half the handwritten work, and the
work it leaves is an induction, which is what the owner has not yet done in Rattle. agy withdrew its
recommendation of A. Not measured: that the remaining goal needs exactly one lemma.

## Design

### Decided by the owner

- Replace the first project's files in place; tag `36b530a` as `lengths-only`.
- Add `proofs/Guarantee.antt`.
- The model is B, the walk.

### The model (`specs/Lib.antt`, beside `sum`)

```antt
-- The values in a ring, front first: the slot at `head`, then the walk from the next slot.
abbrev pub walk : List ℕ → (head len : ℕ) → List ℕ
walk _ _ zero = []
walk slots head (suc n) = get_or slots head 0 ∷ walk slots ((head + 1) % 8) n
```

`src/main.rt`: `ghost Value = { List ℕ }` and `ghost Ring = { λ slots head len. specs.walk slots head len }`.
The struct, its invariant `head < 8 × len ≤ 8`, and every function body stay as they are.

### The contracts

| Function | Contract |
|---|---|
| `new` | `result ≡ []` |
| `len` | `result ≡ length self.now`; `bounded`: `result ≤ 8` |
| `push`, `room` | `length self.old < 8 → (result ≡ true) × (self.new ≡ self.old ++ [ value ])` |
| `push`, `full` | `length self.old ≡ 8 → (result ≡ false) × (self.new ≡ self.old)` |
| `pop`, `empty` | `length self.old ≡ 0 → (result ≡ None) × (self.new ≡ self.old)` |
| `pop`, `some` | `length self.old > 0 → (result ≡ get_elem? self.old 0) × (self.new ≡ drop 1 self.old)` |
| `sum` | unchanged |

`get_elem?` comes in with `ghost { from native.List use get_elem? };`, as in the probe.

### The one handwritten proof

The open goal is `impl-Ring-push`, `returns-clause-room`. The fact it needs, as a lemma in `proofs/`:

```antt
-- Storing at the slot just past the walk makes the walk one longer, with that value last.
walk_push : (slots : List ℕ) (n head value : ℕ)
    → length slots ≡ 8 → head < 8 → n < 8
    → walk (set slots ((head + n) % 8) value) head (suc n) ≡ walk slots head n ++ [ value ]
```

The lemma goes in a new `proofs/Walk.antt`, wired in by `pub mod Walk` in `proofs/Lib.antt`. First
choice: add it to a rule set for `push` alone, `pub ruleset impl-Ring-push-default_tactic = (auto, ..)`
(a function's own rule set is looked up before the crate's:
`rattle/compiler/proving/prover/src/generated/tactics.rt:33-43`), so that the other functions' proofs
do not pay for it and `push`'s goal stays one the tactic proves and a
bug in `push` still shows as an open goal of `impl-Ring-push`. The `len + 1` against `suc len` bridge may
stop that; a second lemma stated with `n + 1` is the first thing to try.

If the tactic still does not close the goal, a handwritten answer to the goal is NOT simply taken: stop
and ask the owner. A handwritten answer cites the facts of `push`'s body by name, so almost any change to
that body breaks the answer file, whether or not the contract forbids the change. Every entry that
touches `push` would then be "refused" without showing that the contract refuses it, and the break-it
check would say less than it seems to. That trade is the owner's to make.

By induction on `n`, with `head` left general so that the step can use it at `(head + 1) % 8`. The step
also needs that the stored slot is not the front one when `n > 0` (`(head + suc n) % 8 ≢ head` for
`n < 7`). The tactic, or failing that the answer the owner has agreed to, applies the lemma at the
function's `head` and `len`, bridging `len + 1` and `suc len`. The exact statement may change while proving; its meaning may not.

The owner writes this proof or has Claude write it and explain it line by line, as with the invariant in
the first project. Their choice at that point.

If the induction does not go through in two sessions: stop, report the open goal and what was tried, and
ask. Do not weaken `push`'s contract.

### `main` (Claude's call)

`main` shows the order, which the first project could not: push 5, 6 and 7, pop once, and exit with the
value popped plus the length plus the total of `sum`: `result ≡ 17` (5 + 2 + 10). Measured in the probe
without `sum`: a `main` returning the popped value plus the length proves automatically once `push`
states its contents, and does not while that clause is cut. If adding `sum` back stops it closing, keep
`result ≡ 12` and show the order in a proved `#[test]` instead. Either way the README states the exit
status that is checked.

### The helpers and tests at the end of `src/main.rt` (Claude's call)

The five helpers that restate each contract are rewritten to the contracts above. The two edge tests stay
(fill to 8 and push once more; empty and pop once more), with their claims in terms of `len` as now, plus
one new test of order: push 1, 2, 3 and pop three times gives 1, 2, 3.

### Guarding `specs/Lib.antt`

A new `proofs/Examples.antt` holds worked examples proved by `refl`, each a spec applied to fixed values:

- `walk [10, 11, 12, 13, 14, 15, 16, 17] 6 3 ≡ [16, 17, 10]` (wraps)
- `walk [10, 11, 12, 13, 14, 15, 16, 17] 0 8 ≡` the whole list
- `walk` of any slots with length 0 `≡ []`
- `sum [1, 2, 3, 4, 0, 0, 0, 0] ≡ 10`, and `sum [] ≡ 0`

It is wired in by a line `pub mod Examples` in `proofs/Lib.antt` and imports the specs with
`from Rattle.ring.specs use walk, sum`. Measured in the probe: the wrapping example checks by `refl`,
and with one value changed the build fails with an error naming `proofs/Examples.antt`.

### `proofs/Guarantee.antt`

States what the build claims for `main` and holds by `refl`, after
`rattle/tests/programs/set/app/proofs/Guarantee.antt:14-22`: no IO, the exit status, `may_panic = false`,
`total = some usual_assumptions`, `detaches = false`, `limit = none`. It is wired in by a line
`mod Guarantee` in `proofs/Lib.antt`. It stops compiling if `main` loses a mark or a clause. Measured in
the probe: with the status changed the build fails with
`error: computed as far as they go, the two types differ ...` followed by a line
` --> proofs/Guarantee.antt:LINE:COL`. The text check `totality_problems` in `tools/break_it.py` stays as the earlier, clearer
message; the per-function entries stay as the guard for the other functions.

### The break-it check

- Each entry may name the file it changes; the default stays `src/main.rt`. Before anything is changed,
  every entry's text is checked to be in its file exactly once (as now for one file). The changed file
  is restored after every entry, before the next one runs, with signals held off during the write as the
  final restore does now; at the end every file any entry names is restored, under the same rules.
  Today the script restores one file, only at the end (`tools/break_it.py:204-214`).
- Places that name `src/main.rt` alone are brought along: the messages (`tools/break_it.py:222,236`), the script's own note on recovering after a kill
  (`tools/break_it.py:34-35`) and its entry in `docs/accepted-boundaries.md`, which must name every file
  an entry can change (`git checkout -- src/main.rt specs/Lib.antt`).
  The totality check keeps reading `src/main.rt` only; it has no meaning for an `.antt` file.
- When an entry is not as expected, the script prints that build's `error:` lines, the `-->` line after
  each, and the goal lines; if there is no `error:` line at all (Bazel itself failed), its last lines.
  Today it prints only the label, and the files are already restored by then.
- A second accepted reason, beside an open goal: a named proof file fails to check. It is matched as an
  `error:` line followed by a line that is optional spaces, `--> `, an optional path prefix, then
  `proofs/NAME.antt:`. The words after `error:` are not matched; they vary. The file's bare name
  appearing anywhere else in the output does not count.
- New entries change `specs/Lib.antt`: `walk` steps by 2; `walk` always reads slot 0; `walk` of length
  0 is not empty; `sum` drops an item; `sum` of the empty list is 1. Each has to be refused with an
  error in `proofs/Examples.antt`, whatever else also fails. These entries are also what guards the
  examples: with `proofs/Examples.antt` emptied, or removed together with its `pub mod` line, the build
  still passes, and then these entries are no longer refused for their reason, so the check fails.
  (Removing the `pub mod` line alone is refused by the compiler: measured in the probe, "no `mod` line
  names this file".) (The default `0` that `walk` passes to `get_or` is
  not an entry: every index it reads is below 8, so no caller can see the default.)
- The 32 code-bug entries stay in meaning. Three of them quote lines of `main` that change
  (`tools/break_it.py:83,93,100`); their text is rewritten. All expected goals are measured again.
- The contract entries are rewritten against the new contracts: one for each conjunct of each clause
  and one for each guard, so more than today's 10. Each still expects a goal of a restating helper (or
  of `main`, where `main` catches it first).
- One entry weakens `main`'s own contract in `src/main.rt` (`result ≡ 17` to `result ≤ 17`), which no
  proof goal objects to; only `proofs/Guarantee.antt` can refuse it, by the second reason. This entry
  also guards the file: with its claim emptied, or the file removed together with its `mod` line, the
  entry is accepted, and the check fails.
  The real error text is saved and pinned by a unit test, as `tools/real_refusal.txt` is for the first
  reason, with the machine's own paths replaced by `/path/to/project/` as in that file. Nothing with a
  local path goes into this public repository.
- `tools/test_break_it.py`: its tests that assume one source file and one reason
  (`tools/test_break_it.py:116-119,168-174,327-332`) are rewritten, and it gains tests for entries that
  name a file, for the restore after each entry (also when a signal arrives during an entry on
  `specs/Lib.antt`; the fake `bazel` and the whole-script tests at `tools/test_break_it.py:307-317,355-400`
  learn about the second file), for the second reason (including that a bare file name elsewhere in the
  output is not enough), and for the printed errors of an unexpected entry.

### The six known limits

| Entry today | After |
|---|---|
| pop reads the wrong slot | refused (`impl-Ring-pop`, clause `some`) — measured in the probe |
| pop leaves head where it was | refused (`impl-Ring-pop`, clause `some`) — measured |
| a full push wipes the slots | refused (`impl-Ring-push`, clause `full`) — measured |
| push drops its write | refused (`impl-Ring-push`, clause `room`) — expected, to be measured |
| a push with room wipes the other slots | refused (`impl-Ring-push`, clause `room`) — expected, to be measured |
| an empty pop moves head | accepted, and no longer a limit: an empty ring's contents are `[]` wherever `head` points, so no caller can tell. It stays as an entry that must be accepted, relabelled, so the README cannot drift. |

### Documents

- `README.md`: the opening description, "What is proved" and "What is not proved" rewritten; the
  capacity caveat; the new exit status; the break-it section (more than one file, the two reasons, the
  counts); the layout with the new proof files; a line pointing at the tag `lengths-only` for the first
  version.
- `docs/superpowers/specs/2026-12-24-ring-buffer-design.md`: a line at the top saying this design
  follows it and that the tag holds the code it describes.
- `docs/accepted-boundaries.md`: remove "Buffer contents are not specified"; narrow "Wrong changes outside
  `src/main.rt` are not tried" to what is left (`BUILD.bazel`, `MODULE.bazel`, and why `proofs/` needs no
  entries); add the capacity caveat.

## Order of work

1. Tag `36b530a` as `lengths-only`, locally.
2. The model and the contracts, with `push`'s `room` clause cut for the moment to
   `(result ≡ true) × (length self.new ≡ length self.old + 1)`, so the build passes and everything
   automatic is seen to be automatic. The length has to stay in the cut clause: `main` and the two edge
   tests count on it. Measured in the probe: `push` proves automatically with this cut clause, and with
   `result ≡ true` alone a `main` that reads the length fails. `main` and the tests stay as they are;
   the helpers are rewritten, `pushes`' `room` clause to the same cut clause. Not yet measured: that `sum`, the `bounded`
   clause, the tests and the helpers all still pass at this step; the step is done when the build says so.
3. The lemma, in `push`'s rule set (a handwritten answer only with the owner's yes); restore `push`'s
   full clause, in `pushes` too. The owner reads the lemma's proof with the line-by-line explanation
   before this step counts as done (goal 4). Then the new `main`
   and the test of order, which both need that clause. Build passes.
4. `proofs/Examples.antt` and `proofs/Guarantee.antt`.
5. The break-it check: entries per file, the spec entries, the rewritten contract entries, the flipped
   known limits, the Guarantee entry; its unit tests.
6. README, accepted boundaries, the note on the first design.
7. Code review rounds until clean, then the test audit, as for the first project.
8. `bazel build //:ring`, run `./bazel-bin/ring` and check its exit status, run `tools/break_it.py` and
   `tools/test_break_it.py`; all as expected. Earlier: the build and the program's exit status are
   checked at the end of steps 2, 3 and 4; both scripts are run at the end of step 5. The break-it
   script is not run between steps 2 and 5, where its entries no longer match the source.
9. Push the work and the tag.

Step 2 must not be committed as finished work: a commit with the cut clause says so in its message, and
step 3 follows before anything is called done.

## Left to the builder

- The exact proof of `walk_push`, and whether it needs helper lemmas (a modular fact about `% 8`, the
  `suc`/`+ 1` bridge).
- The expected goal name of every entry, by measurement.
- The exact text of `proofs/Examples.antt` and `proofs/Guarantee.antt`, checked against the generated
  names the compiler prints.

## Review record

Folded from agy's first round, each checked: the cut clause in step 2 has to keep the length; the
restore after each entry; where the lemma lives and the rule-set-first choice; the strict match for the
second reason; that the spec entries and the Guarantee entry are what guard the two wiring lines; the
three entries that quote `main`; the count of contract entries; what the probe did not cover.

Folded from agy's fourth round: which checks run after which step; local paths are taken out of the
saved error text.

Folded from agy's third round: a rule set for `push` alone, and no leftover mention of a handwritten
answer as the plan; the totality check stays on `src/main.rt`; what is printed for an unexpected entry;
running the program and the checks is a step; the owner's reading of the lemma is a step. The probe
files the measured claims rest on are in the scratch copy's `pb/` and are not part of this repository.

Folded from agy's second round, each checked: a proof file left without its `mod` line is refused by
the compiler, so the guards are against emptying or removing the file (measured; the first round had
this wrong); `pushes` takes the cut clause in step 2; a handwritten answer for `push` goes to the owner
first; the restore and the pre-check for several files, and the places that name one file; printing the
errors of an unexpected entry; the tag is pushed last; the README and the first design are brought along.

Folded from Claude's own pass, each measured in the probe: `main` and the test of order cannot move
before `push` states its contents (order of work, steps 2 and 3); how the two new proof files are wired
in; the text of the error when a proof file fails.

## Stand-downs

- Deleting one worked example leaves the others catching the spec entries, so a single example can go
  missing unseen. Stood down: every guard in this project can be deleted by hand, and the examples are
  short enough to read (`proofs/Examples.antt`, five lines of claims).
- A general lemma that `walk` equals rotate-then-take, as a stronger guard for the spec than examples.
  Stood down: it is the handwritten work of approach A, which the probe measured as the larger one, and
  `len` and `pop`'s clauses already pin `walk` on every valid ring.
