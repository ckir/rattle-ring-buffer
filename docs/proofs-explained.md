# The proofs written by hand, line by line

This is for a reader who is new to Rattle. It explains the three proofs in `proofs/Walk.antt` and
the three lines in `proofs/Lib.antt` that put them to use. The loop invariant for `sum`, in
`proofs/Invariants.antt`, dates from the first version and is not covered here.

## Why the build needs them

The contracts in `src/main.rt` speak of the buffer as a list: its values, front first. The code
doesn't keep such a list. It keeps sixteen slots, a position `head` and a count `len`. The link
between the two is `walk`, in `specs/Lib.antt`:

```antt
walk _ _ zero = []
walk slots head (suc n) = get_or slots head 0 ∷ walk slots ((head + 1) % 16) n
```

Read it as two rules. A walk of no values is the empty list. A walk of one or more values is the
slot at `head`, followed by a walk of one fewer from the next slot. `% 16` is what makes the next
slot after 15 be slot 0.

So when `len` promises `result ≡ length self.now`, the build has to show that the count the code
keeps equals the length of `walk slots head len`. With eight slots, Rattle's automatic tactic did
that by trying every count from 0 to 8. Its main step tries every case only for numbers known to be
at most 8. At sixteen the goals stay open (measured), and the tactic can't see a fact about a walk
of *any* length by itself. That
takes an argument that works for every length at once, which is what induction is.

## Reading the notation

- `ℕ` is a natural number: 0, 1, 2 and so on. `List ℕ` is a list of them.
- Every natural number is either `zero` or `suc m`, "the one after `m`". So 3 is
  `suc (suc (suc zero))`. A proof about every number can therefore be given as two cases: one for
  `zero`, one for `suc m`.
- `a ≡ b` is the claim that `a` and `b` are equal.
- A line such as `name : (x : ℕ) → claim` says: for every number `x`, the claim holds. The lines
  under it, starting with `name`, are the proof.
- `∷` puts a value in front of a list. `++` joins two lists. `[ value ]` is the list of one value.
- `get_or slots i 0` reads slot `i`, or gives 0 if there is no such slot. `get_elem? slots i` reads
  slot `i` and says whether there was one: `Some value` or `None`. `set slots i value` is the list
  with slot `i` replaced.

Four words do the proving:

- `refl`: "both sides are the same once you work them out". It needs no help.
- `grind`: Rattle's general tactic. It rewrites with definitions and with the facts it is handed in
  brackets, and tries to close the goal.
- `omega`: a tactic for plain arithmetic with `+`, `<`, `≤` and remainders by a fixed number.
- `absurd`: "this case can't happen". It is handed a proof that the case contradicts itself.

## What induction means here

To prove a claim about a walk of every length `n`:

1. Prove it for a walk of nothing (`zero`).
2. Prove it for a walk of `suc m` values, *while being allowed to use the claim for `m`*.

That is enough for every length. The claim for 0 is the first case. The claim for 1 follows by the
second case from the claim for 0, the claim for 2 from the claim for 1, and so on, as far as you
like. In the proof text, "being allowed to use the claim for `m`" shows up as the proof calling
itself with `m`. That is the recursive call.

## `walk_length`: a walk of `n` slots gives `n` values

```antt
pub walk_length : (slots : List ℕ) (head n : ℕ) → length (walk slots head n) ≡ n
walk_length slots head zero = refl
walk_length slots head (suc m) = grind (walk_length slots ((head + 1) % 16) m)
```

Line 1 is the claim: for any slots, any starting position and any count `n`, the walk has length
`n`.

Line 2 is the case `n = zero`. By the first rule of `walk`, the walk is `[]`, whose length is 0.
Both sides work out to 0, so `refl` is enough.

Line 3 is the case `n = suc m`. By the second rule of `walk`, the walk is one value in front of a
walk of `m` from the next slot. Its length is therefore one more than the length of that shorter
walk. What is the length of the shorter walk? That is this same claim, for `m`, starting at
`(head + 1) % 16`. The text in brackets is exactly that: the lemma, called for the next slot and
for `m`. `grind` takes it, unfolds `walk` once, and finishes: one more than `m` is `suc m`.

Notice that the recursive call starts from a *different* `head`. That is allowed because the claim
is for every `head`.

Without the recursive call the build fails on line 3: `grind` says it found no proof. The break-it
check tries exactly that.

## `walk_push`: writing just past a walk adds the value at the back

```antt
pub walk_push : (slots : List ℕ) (head n value : ℕ)
    → length slots ≡ 16 → head < 16 → n < 16
    → walk (set slots ((head + n) % 16) value) head (suc n) ≡ walk slots head n ++ [ value ]
walk_push slots head zero value whole inside few = grind (elements)
walk_push slots head (suc m) value whole inside few =
    let next : (head + 1) % 16 < 16 = omega in
    let fewer : m < 16 = omega in
    grind (elements, walk_push slots ((head + 1) % 16) m value whole next fewer)
```

This is what `push` does. It writes `value` into slot `(head + len) % 16`, the slot just past the
values held, and adds one to the count.

Lines 1 to 3 are the claim. Given three facts, that there are sixteen slots, that `head` is below
16 and that `n` is below 16 (there is room), the walk of `n + 1` values over the slots *after* the
write equals the walk of `n` values over the slots *before* it, with `value` joined at the end.

In the proof lines, `whole`, `inside` and `few` are the names given to those three facts, in the
order they appear in the claim.

Line 4 is the case `n = zero`. Nothing is held. The write goes to slot `head` itself, and a walk of
one value reads it straight back. `grind` needs to know that reading a slot you have just written
gives what you wrote. That is one of the library's facts about lists, collected under the name
`elements`. Without `elements` this line fails.

Lines 5 to 8 are the case `n = suc m`. The first value of both walks is slot `head`, which the
write did not touch, since the write is `suc m` slots further on and there are fewer than sixteen
values. After that first value, what is left on each side is the same claim again: starting one
slot on, with `m` values. So the proof calls itself for `(head + 1) % 16` and `m`.

But the lemma wants its three facts for the new starting point too:

- `whole` (sixteen slots) is unchanged, so it is passed on as it is.
- Line 6 proves `next`: the new starting point is below 16. A remainder by 16 always is, and `omega`
  knows that.
- Line 7 proves `fewer`: `m` is below 16. That follows from `few`, which says `suc m` is; `omega`
  finds it.

Line 8 hands `grind` the library's `elements` and the recursive call with its three facts.
`elements` is needed here for "the write did not touch slot `head`".

This is why `head` has to be free in the claim. A lemma only about walks from slot 0 could not call
itself, because its own next step starts from slot 1.

## `walk_first`: the first value of a walk is the slot at `head`

```antt
pub walk_first : (slots : List ℕ) (head n : ℕ) → 0 < n → head < length slots
    → get_elem? (walk slots head n) 0 ≡ get_elem? slots head
walk_first slots head zero some inside = absurd omega
walk_first slots head (suc m) some inside = grind (get_elem?-eq-get_or slots 0)
```

`pop` reads the slot at `head` and promises that this is the first value of the list. The claim
says so: if the walk has at least one value (`0 < n`) and `head` is a real slot, then asking the
walk for its value number 0 gives the same answer as asking the slots for slot `head`.

This one is by cases but it is not an induction: neither case calls the lemma again.

Line 3 is the case `n = zero`. But the claim only speaks of `0 < n`, and here that would be `0 < 0`.
The fact named `some` is that impossible statement. `omega` shows it contradicts itself, and
`absurd` uses that to dismiss the case. There is nothing to prove about a situation that can't
arise.

Line 4 is the case `n = suc m`. The walk starts with `get_or slots head 0`, by the second rule of
`walk`. The claim, though, is written with `get_elem?`. Those are two ways of reading the same slot,
and the library has a lemma that says they agree when the slot exists: `get_elem?-eq-get_or`. It is
handed the list (`slots`) and the fallback value that `get_or` was given. That is what the `0` is:
the fallback, not a position. `grind` does the rest.

## The three lines that put them to use

```antt
pub ruleset default_tactic = (auto, walk_length)
pub ruleset impl-Ring-push-default_tactic = (auto, walk_length, walk_push)
pub ruleset impl-Ring-pop-default_tactic = (auto, walk_first)
```

A rule set is a list of facts that the automatic tactic may use on a function's goals. `auto` is
Rattle's standard list of library facts, the one every program gets when it says nothing. Naming a
lemma beside it lets the tactic use that lemma wherever it fits.

- The first line is for every function that has no line of its own. `len` is one: with
  `walk_length` it can show that the count equals the length of the list.
- `push` has its own line. A function's own line replaces the general one, it does not add to it.
  So `walk_length` is named again, beside `walk_push`.
- `pop` needs only `walk_first`.

Each lemma named in these lines is needed. Take any one out and a goal of that function opens
again. The break-it check does that for all four. `auto` is different: this program builds without
it today. It stays so that these lines add to what Rattle gives by default and take nothing away.
