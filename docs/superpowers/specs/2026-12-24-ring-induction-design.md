# Third version: a ring whose proofs need induction

Date: 2026-12-24. Status: approved by the owner on 2026-12-24, and built. Two things came out
otherwise in the build: the examples had to change together with the capacity (the build is not
green without them), and one break-it entry was reworded (at sixteen slots `pop` itself refused a
weakened contract that its helper is meant to refuse).

## Intent

The owner is new to Rattle and uses this repository to learn it. The first version proved a ring
buffer's length; the second proved its contents, and needed no lemma, because at 8 slots Rattle's
automatic tactic tries every length. The owner then ruled: a proof by induction in a later project.

This version is that project. Its centre is two lemmas proved by induction that the build cannot
pass without, each explained line by line so that the owner can read them and say what every line
is for. It is a learning project. The owner has said they will not rule on technical choices in a
language they do not know yet; those were settled with the review peer (agy) and are recorded here
with their reasons.

## Goals

1. The buffer holds 16 values instead of 8, with the same contracts as now.
2. `bazel build //:ring` passes, and fails if the recursive call is taken out of either inductive
   lemma, or if either lemma is taken out of the rule set that uses it.
3. Every handwritten proof has an explanation the owner has read: what it claims, why the claim is
   needed, and what each line does. A proof counts as done when the owner has said back, in a
   sentence or two of their own, what it claims and how its two cases work (my call; agy's panel
   found "says they follow it" too weak a test of the anti-goal below).
4. Everything the second version checked is still checked: the helpers that restate contracts, the
   proved tests, the worked examples, the claim about `main`, and the break-it check with its tests.
5. The README says what is proved by hand and why 16 needs it when 8 did not.
6. The current version stays reachable under a tag.

## Non-goals

- A capacity given as a type parameter, or a buffer backed by `Vec`. Both add Rattle machinery that
  has nothing to do with induction (see Approaches).
- New operations on the buffer, or a different element type.
- A general theory of walks. Only the lemmas the build needs.
- Teaching AnTT as a whole. The explanations cover what these proofs use.

## Anti-goals

- A proof the owner cannot explain. If a lemma cannot be made readable, the design is wrong, and
  that is reported instead of hidden behind a tactic call.
- An induction the build does not need (the second version's first attempt had one).
- A weaker contract, or a goal closed with `unproved`, `axioms` or `proved = False`.
- The README claiming more than the build and the break-it check show.

## Constraints

- Rattle at commit `3237c1496`, in `../rattle-src`, read-only. x86_64 Linux. No `std`.
- The repository is public. Commits use the owner's GitHub noreply address. No local path goes into
  a committed file.
- Work happens on the branch `ring-induction`. The tag for the current version is made locally and
  pushed last. Nothing is pushed without the owner's go-ahead.
- `sum` and `main`'s use of it keep eight items: they are not part of the buffer.

## Approaches

Four ways to make the induction necessary were weighed, with agy consulted twice
(`ALIGNED` on the second turn).

- **A. Fixed capacity 16. Chosen.** Measured in a scratch copy: with no lemma, `len`, `push` and
  `pop` have open goals; with the lemmas below the build passes and the program exits with 17; with
  the recursive call removed from either inductive lemma the build fails. It is the smallest change
  to the code, and tests that fill the buffer stay short. agy first preferred a capacity above 256,
  the tactic's second limit, in case 16 was still tried case by case; the measurement shows it is
  not, and agy withdrew that.
- **B. Capacity as a type parameter.** Rejected: Rattle marks the way a model sees such a parameter
  as provisional (`rattle/compiler/proving/statements/README.md:398`), the wrap-around arithmetic
  loses the facts the tactic has for a literal 16, and a zero capacity and overflow of
  `head + len` become new cases. A general lemma tried earlier in scratch failed at its recursive
  step.
- **C. A buffer over `Vec`.** Rejected: it needs `std`, and allocation can abort, which conflicts
  with the claim that `main` never panics.
- **D. Keep 8 and prove a general lemma beside the code.** Rejected: the build would not need it.

Where it lives: **in place, with the current version tagged** (as was done for the first version),
not a second package. One program, one README, one break-it check; updating the check's literals is
less work than keeping two of everything. agy first preferred a second package and withdrew that.

The walk keeps `% 16`, as the code has it, and is not rewritten as a single wrap: with a literal 16
the tactic handles the arithmetic, so the owner meets induction and not laws of remainders.

How the owner learns (my call, the owner can change it): I write each proof, then explain it line
by line in the conversation and in comments; the owner reads it and asks until it is clear. The
owner is not asked to produce proof text.

## Design

### Code and contracts

`src/main.rt` changes only in its numbers: `[u32; 16]`, `[0; 16]`, `% 16`, `== 16`, the invariant
`head < 16 × len ≤ 16`, and `16` in the clauses `bounded`, `fits`, `room` and `full`, in the
function and in the helpers that restate it; `held ≤ 16` in the test `contracts_are_restated`; and
the comments that say "eight" or "8" of the buffer (lines 4, 97 and 170 today). `sum`, `total_of`
and their `[u32; 8]` stay. `specs/Lib.antt`: `walk` steps by `% 16`. The contracts
keep their shape:

| Function | Promise |
|---|---|
| `new` | the buffer is empty |
| `len` | the number of values, at most 16 |
| `push` | the buffer held at most 16; with room, `true` and the value added at the back; full, `false` and unchanged |
| `pop` | empty, `None` and unchanged; otherwise the first value, and the rest remains |
| `sum`, `main` | unchanged; `main` exits with 17 |

### The proofs (`proofs/Walk.antt`, `proofs/Lib.antt`)

The texts below built in the scratch copy, with the tests and helpers at 16 in place
(`//:ring` and `//:ring.tests`, about five seconds). Names may change; shapes are expected to stay.

```antt
pub walk_length : (slots : List ℕ) (head n : ℕ) → length (walk slots head n) ≡ n
walk_length slots head zero = refl
walk_length slots head (suc m) = grind (walk_length slots ((head + 1) % 16) m)

pub walk_push : (slots : List ℕ) (head n value : ℕ)
    → length slots ≡ 16 → head < 16 → n < 16
    → walk (set slots ((head + n) % 16) value) head (suc n) ≡ walk slots head n ++ [ value ]
walk_push slots head zero value whole inside few = grind (elements)
walk_push slots head (suc m) value whole inside few =
    let next : (head + 1) % 16 < 16 = omega in
    let fewer : m < 16 = omega in
    grind (elements, walk_push slots ((head + 1) % 16) m value whole next fewer)

pub walk_first : (slots : List ℕ) (head n : ℕ) → 0 < n → head < length slots
    → get_elem? (walk slots head n) 0 ≡ get_elem? slots head
walk_first slots head zero some inside = absurd omega
walk_first slots head (suc m) some inside = grind (get_elem?-eq-get_or slots 0)
```

Two lemmas by induction on the number of values walked. `walk_length` (needed by `len`, and by
everything that speaks of the length): a walk of `n` slots gives `n` values. `walk_push` (needed by
`push`): writing the slot just past a walk gives the same values with the new one at the end. Its
recursive step moves `head` one slot on and walks one fewer, which is why `head` must be free in
the statement.

One small fact by cases, not by induction, for `pop`: when at least one value is held, the first
value of the walk is what the slot at `head` holds (`walk_first`). It uses the library lemma
`get_elem?-eq-get_or` (`antt/lib/native/src/List.antt:219`), which relates the two ways of reading a
slot.

Wiring, as built in scratch, in `proofs/Lib.antt`:

```antt
pub ruleset default_tactic = (auto, walk_length)
pub ruleset impl-Ring-push-default_tactic = (auto, walk_length, walk_push)
pub ruleset impl-Ring-pop-default_tactic = (auto, walk_first)
```

A function's own rule set replaces the crate's, so `walk_length` is named in two. No goal is
answered by hand. Measured and left out as unneeded: a lemma for the rest of the walk after `pop`,
the library's `elements` in the rule sets, `lengths` inside `walk_push`, and `walk_length` in
`pop`'s. (An earlier draft answered
`pop`'s goal by hand in eleven lines; the builder check asked what that would do to the break-it
entries for `pop`, and a differently stated `walk_first` made it unnecessary.)

### What guards the proofs

- **Each lemma is needed.** The break-it check gains entries on `proofs/Walk.antt` that take out
  the recursive call of `walk_length` and of `walk_push` and nothing else (`walk_push` keeps
  `elements` and its two `let` lines, which are then unused; measured: no other error appears); the build has to fail in that file with the tactic's "found no proof" at
  the changed lemma, not with any error. Four entries on `proofs/Lib.antt`: `walk_length` out of the
  crate's rule set (a goal of `len` has to open), `walk_length` out of `push`'s (goals of `push`),
  `walk_push` out of `push`'s (the goal `room`), `walk_first` out of `pop`'s (the goal `some`). All
  six were measured in scratch on 2026-12-24 and fail as said. The check already takes any file as
  an entry's target (`tools/break_it.py`, "An entry may name another file to change"); what changes
  is the recovery command in its docstring, the accepted boundary on untried proof changes, and the
  test that a proof-file failure is at the changed place.
- **Entries on `pop` keep expecting its goal.** Measured: with the rule sets above, a `pop` that
  moves `head` by two opens `returns-clause-some` as today.
- **The examples** in `proofs/Examples.antt` use a 16-slot list and include a walk that wraps past
  slot 15.
- **The tests** in `src/main.rt`: fill to 16 and push once more; empty and pop once more; order
  kept. No test for the wrap is added: tests see the buffer only through its contracts, which speak
  of the list, so such a test would prove nothing the others do not (found in the second version).
  The wrap is covered where it lives: `walk_push` holds for every `head`, and an example walks past
  slot 15.
- **The claim about `main`** in `proofs/Guarantee.antt` is unchanged.
- Existing break-it entries keep their meaning with 16 for 8. Every expectation is measured again.

### Documents

- `README.md`: 16 slots wherever it says 8 or eighth of the buffer (the invariant, `push`, `len`,
  the walk, the tests, "What is not proved"); the paragraph that says no lemma is needed; the number
  of break-it entries; the list of files; a section "The proofs written by hand" naming the loop invariant of `sum`
  and the lemmas, each with one or two plain sentences; why 16 needs them when 8 did not; the tag of
  the second version beside `lengths-only`.
- `docs/proofs-explained.md` (new): the line-by-line explanation of each handwritten proof, written
  for a reader new to Rattle, including what induction means here: prove it for a walk of nothing,
  then for one more value assuming it for one fewer. It has to cover, at the least, the points a
  beginner would otherwise meet without warning (agy's panel, round 2): what `zero` and `suc m`
  are; what `refl`, `grind`, `omega` and `absurd` each do, in a sentence; why `walk_push` first
  proves two small facts (`next`, `fewer`) and what they are handed to; what `elements` brings and
  that the proof fails without it (measured); why `walk_first` has a case that can never happen
  and how `absurd omega` dismisses it; why the library lemma is given `slots` and `0` (the `0` is
  the fallback value of `get_or`, not a position); and why `walk_length` is named in two rule
  sets.
- `docs/accepted-boundaries.md`: "at most 8 values" in the entry on what callers learn becomes 16;
  the capacity entry now says the lemmas exist and at which capacity
  the tactic stops trying every case; the helpers' note; what the check tries in `proofs/`.
- The second design gets a line pointing here.

### Known limits (to state, not to fix)

- The lemmas are for 16. Another capacity needs the same lemmas with another number.
- `walk_first` is not an induction; `walk_length` and `walk_push` are.
- The four helper clauses that no entry reads, and the definitions checked by examples, stay as
  recorded in `docs/accepted-boundaries.md`.

- The need for induction at 16 rests on the automatic tactic trying every case only up to 8
  (`antt/crates/antt-tactics/src/grind/returns.rs:38`, `FEW = [8, 256]`) at Rattle `3237c1496`. A
  later Rattle that tries more would make the lemmas unneeded; the break-it entries above would then
  report it, which is the intended alarm.

## Order of work

1. Tag the current version locally (`capacity-8`). Change the capacity in code, spec, helpers and
   tests; see the build fail with the goals of `len`, `push` and `pop` open (the reason for the
   lemmas, kept as output to show the owner).
2. `walk_length`, wired; `len`'s goal closes. Explain it; the owner reads it.
3. `walk_push`, wired; `push` closes. Explain it; the owner reads it.
4. `walk_first`, wired; `pop` closes. Explain it; the owner reads it.
   After this step the build passes, tests and helpers included (their numbers changed in step 1),
   and the program exits with 17.
5. Examples at 16 slots; guarantee checked.
6. Break-it: `proofs/` files as targets (tests first), entries for the lemmas, every expectation
   measured; its own tests.
7. Documents.
8. All checks; reviews (capstone, test audit, or the owner's waiver); checks again; then, with the
   owner's go-ahead, merge to `main` and push `main` and the tag.

Steps 2 to 4 each wait for the owner's reading. If the owner is away, the work may go on to the
next step, and the readings are collected before step 8.

## Left to the builder

- Names of lemmas and of the tag; the wording of comments.
- If a test or helper does not prove at 16 in the real build (it did in scratch): add the needed
  lemma to that function's rule set; a new handwritten proof is reported to the owner first.
- The exact new entries, their texts and expected results (measured, not predicted).
- How `tools/break_it.py` names and restores a third and fourth file.

## Review record

- agy, design fork, two turns (`.clavity/scratch/ring-induction/`): first turn recommended a
  capacity above 256 in a second package; second turn, pointed at the scratch build, agreed on 16,
  in place with a tag, `% 16` kept. Its lemma for `pop` (`walk_cons`) did not build as written and
  did not close the goal once corrected; the facts above replace it.
- agy, panel round 1 (`.clavity/scratch/ring-induction-panel/agy-r1.md`), nine findings, each
  measured before folding. Folded: the rule sets written out in full and three rule-set entries
  (its doubt that removing `walk_length` from one set would show was measured: each removal opens
  goals); the recursive-call entries keep the other lemmas and must fail at the changed lemma; the
  lists of places that say 8 in the code, the README and the boundaries; the reliance on the
  tactic's limit; a stronger test of goal 3. The order of `walk_push`'s parameters as written here
  (`head n value`) was built and passes.
- agy, panel round 2 (`.clavity/scratch/ring-induction-panel/agy-r2.md`), three findings. Two
  named pieces of the proofs the design did not say would be explained: folded into the list for
  `docs/proofs-explained.md`. One asked whether unused `let` lines give another error when the
  recursive call is removed: measured, they do not. While measuring, `lengths` and `only (some)`
  were found unneeded and removed from the proofs above.
- Builder check (fresh reader): asked what a hand answer for `pop` does to the break-it entries
  that expect `pop`'s goal, and whether tests and helpers prove at 16. Both measured: `pop` now
  closes from a rule set, and the full file with a 17-push test builds.
