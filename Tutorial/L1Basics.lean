import Mathlib

/-!
# Lesson 1: Lean basics

## How to use these files

* Open this file in Neovim and press `<Space>Li` to open the infoview
  (`<Space>L` shows all Lean keys: `Lg` jump to infoview, `Ls` accept an `exact?` suggestion,
  `Lu` how to type the symbol under the cursor, `Lr` restart Lean for this file).
* Move the cursor line by line. The infoview shows:
  - the result of `#eval` / `#check` commands under the cursor,
  - inside a proof (`by ...`), the current GOAL: hypotheses above the line, the target below.
* Every `sorry` is an exercise. Replace it with a proof. You are done with a lesson when the
  yellow "declaration uses 'sorry'" warnings are gone.
* Stuck? Solutions are in `Tutorial/Solutions.lean`.
* Check a whole lesson from the shell: `lake build Tutorial`.

## About notation

These files are ASCII: `Real`, `Nat`, `->`, `forall`, `exists`, `fun x => ...`, `<=`.
Mathlib and the infoview print the Unicode forms (double-struck R for `Real`, arrows, the
big-sigma for sums). In Neovim you type those with backslash abbreviations,
e.g. `\R`, `\to`, `\forall`, `\le`, `\sum`. Both forms mean exactly the same thing.
-/

namespace Tutorial

/-! ## 1. Evaluate and check

`#eval` computes a value. `#check` shows the type of an expression.
Put the cursor on each line and read the infoview. -/

#eval 2 + 3              -- 5
#check 2 + 3             -- 2 + 3 : Nat
#check (2 : Real)        -- a real number: the type annotation picks the type
#check Nat -> Nat        -- the type of functions from Nat to Nat

/-! ## 2. Definitions

`def name (arguments) : ResultType := body` -/

def double (n : Nat) : Nat := 2 * n

#eval double 21          -- 42

/-- A quadratic stage cost, MPPI style. Real arithmetic cannot be run by `#eval`,
so Lean asks for `noncomputable`. -/
noncomputable def cost (x u : Real) : Real := x ^ 2 + u ^ 2

#check cost              -- cost : Real -> Real -> Real

/-! ## 3. Propositions and proofs

A statement like `2 + 2 = 4` is a value of type `Prop`.
A PROOF of a statement `P` is a value whose type is `P`.
Lean checks a proof exactly like it checks types: if it type-checks, it is correct. -/

#check (2 + 2 = 4)       -- 2 + 2 = 4 : Prop

-- `rfl` ("reflexivity") proves `a = a`, also when both sides compute to the same value.
example : 2 + 2 = 4 := rfl

-- `theorem` and `example` both state and prove something; `example` has no name.
theorem double_three : double 3 = 6 := rfl

-- Most proofs use tactic mode: `by` followed by tactics that transform the goal.
-- Put the cursor after `by`, then after each tactic, and watch the goal change.
theorem double_eq_add (n : Nat) : double n = n + n := by
  unfold double          -- goal: 2 * n = n + n
  ring                   -- `ring` proves equalities of commutative-ring expressions

-- Real numbers: `norm_num` proves numeric facts.
example : (2 : Real) + 2 = 4 := by norm_num

/-! ## 4. Exercises -/

-- Exercise 1.1: a fact that just computes.
example : double 5 = 10 := rfl

-- Exercise 1.2: hint: `unfold double`, then `ring`.
example (a b : Nat) : double (a + b) = double a + double b := by
  unfold double
  ring

-- Exercise 1.3: with zero input, the cost is the state cost. Hint: `unfold cost`, `ring`.
example (x : Real) : cost x 0 = x ^ 2 := by
  unfold cost
  ring

-- Exercise 1.4: `#check` the type of `cost 1`. What is it, and why?
-- (No proof needed: write the `#check` line and read the infoview.)

end Tutorial
