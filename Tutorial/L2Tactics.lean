import Mathlib

/-!
# Lesson 2: tactics

## The whole idea in four lines

Put the cursor on a line inside a proof. The infoview shows:

    hp : P        <- ABOVE the line: things you HAVE (hypotheses)
    hq : Q
    |- P /\ Q     <- AFTER `|-`: the thing you MUST PROVE (the goal)

* A hypothesis `hp : P` is a box labelled `hp` that holds a proof of `P`.
  The name is free; `hp` just means "the proof of P".
* `h : P -> Q` is a machine: give it a proof of `P`, it returns a proof of `Q`.
  So `h hp` is a proof of `Q`.
* A tactic changes the goal (and sometimes adds a hypothesis).
* You are done when the infoview says "No goals".

Choose the tactic by the SHAPE of the goal (table below):
goal is `A -> B`? use `intro`. Goal is `A /\ B`? use `constructor`.
`constructor` on an `->` goal is the classic mistake: it is the wrong shape.

## Logic: what the goal looks like, and the tactic that attacks it

| goal / hypothesis          | ASCII           | to PROVE it           | to USE a hypothesis `h`       |
|----------------------------|-----------------|-----------------------|-------------------------------|
| implication                | `P -> Q`        | `intro hp`            | `apply h` or `h hp`           |
| for all                    | `forall x, P x` | `intro x`             | `h a` (specialize to `a`)     |
| and                        | `P /\ Q`        | `constructor`         | `h.1`, `h.2`                  |
| or                         | `P \/ Q`        | `left` / `right`      | `rcases h with hp \| hq`      |
| exists                     | `exists x, P x` | `use a`               | `obtain ...` (see Solutions)  |
| iff                        | `P <-> Q`       | `constructor`         | `h.mp`, `h.mpr`, `rw [h]`     |
| equality                   | `a = b`         | `rfl`, `ring`, ...    | `rw [h]` (replace a by b)     |

Closing tactics:
* `exact e`    the term `e` has exactly the goal's type
* `rfl`        both sides are the same
* `ring`       ring identities (`(a+b)^2 = ...`)
* `linarith`   linear (in)equalities that follow from hypotheses
* `nlinarith`  like linarith, also multiplies hypotheses
* `positivity` goals `0 < e` or `0 <= e` from the shape of `e`
* `norm_num`   numeric facts
* `simp`       simplify with Mathlib's simp lemmas
-/

namespace Tutorial

/-! ## Worked examples. Step through each one with the infoview open. -/

example (P Q : Prop) (hp : P) (hq : Q) : P /\ Q := by
  constructor            -- two goals: P, then Q
  . exact hp             -- `.` focuses on the first goal
  . exact hq

example (P Q : Prop) (hpq : P -> Q) (hp : P) : Q := by
  apply hpq              -- "to get Q it is enough to get P": goal becomes P
  exact hp

-- Same idea, with the infoview written out after every line.
-- Goal `P -> Q`: "assume P, then show Q".
example (P Q : Prop) (hpq : P -> Q) : P -> Q := by
  -- HAVE: hpq : P -> Q          MUST PROVE: P -> Q   (shape `->`, so intro)
  intro hp
  -- HAVE: hpq : P -> Q, hp : P  MUST PROVE: Q        (hpq makes Q from P)
  apply hpq
  -- HAVE: hpq : P -> Q, hp : P  MUST PROVE: P        (we have it: hp)
  exact hp
  -- No goals. Done.

example (P Q : Prop) : P /\ Q -> Q /\ P := by
  intro h                -- h : P /\ Q, goal Q /\ P
  exact And.intro h.2 h.1

example : exists n : Nat, n + 2 = 5 := by
  use 3                  -- Lean checks 3 + 2 = 5 by itself

example : forall x : Real, 0 <= x ^ 2 := by
  intro x
  positivity

example (a b c : Real) (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1, h2]            -- rewrite a to b, then b to c; the goal `c = c` closes by rfl

-- `calc` writes a chain of steps, each with its own proof.
example (a b : Real) (h : a = 2 * b) (hb : b = 3) : a + 1 = 7 := by
  calc a + 1 = 2 * b + 1 := by rw [h]
    _ = 2 * 3 + 1 := by rw [hb]
    _ = 7 := by norm_num

example (x y : Real) (hx : 0 < x) (hxy : x < y) : 0 < y := by
  linarith

/-! ## Exercises -/

-- Exercise 2.1: chain two implications.
-- Hint: goal shape is `->`, so start with `intro hp` (NOT `constructor`).
-- Then copy the walk-through example above, with one extra `apply`.
example (P Q R : Prop) (hpq : P -> Q) (hqr : Q -> R) : P -> R := by
  sorry

-- Exercise 2.2: hint: `intro h`, then `rcases h with hp | hq`, then `left`/`right`.
example (P Q : Prop) : P \/ Q -> Q \/ P := by
  sorry

-- Exercise 2.3: give a witness with `use`, then close the arithmetic with `norm_num`.
example : exists x : Real, x ^ 2 = 4 := by
  sorry

-- Exercise 2.4: two linear equations. One tactic is enough.
example (x y : Real) (h1 : x + y = 3) (h2 : x - y = 1) : x = 2 := by
  sorry

-- Exercise 2.5: expand a square.
example (a b : Real) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  sorry

-- Exercise 2.6: hint: `have hab : 0 < a * b := mul_pos ha hb`, then `linarith`.
example (a b : Real) (ha : 0 < a) (hb : 0 < b) : 0 < a * b + a := by
  sorry

end Tutorial
