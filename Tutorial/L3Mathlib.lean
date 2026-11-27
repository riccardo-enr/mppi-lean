import Mathlib

/-!
# Lesson 3: finding things in Mathlib

Mathlib has around 250k theorems. You never memorize them; you search.

## 1. Names follow the statement

Lemma names spell out the statement, conclusion first:
* `mul_pos      : 0 < a -> 0 < b -> 0 < a * b`
* `add_comm     : a + b = b + a`
* `Real.exp_pos : forall x, 0 < Real.exp x`
* `Real.exp_add : Real.exp (x + y) = Real.exp x * Real.exp y`
* `div_pos      : 0 < a -> 0 < b -> 0 < a / b`
* `Finset.sum_div : (sum_i f i) / a = sum_i (f i / a)`

So to find "exp is monotone", guess `Real.exp_lt_exp` or `Real.exp_le_exp`, then `#check` it.

## 2. Search tactics (run them, then paste the suggestion in their place)

* `exact?`  finds a lemma that closes the goal
* `apply?`  finds lemmas whose conclusion matches the goal
* `rw?`     finds rewrites
* `simp?`   runs simp and prints the lemmas it used

They can be slow; never leave them in finished code.

## 3. Search websites

* Loogle (search by type pattern): https://loogle.lean-lang.org
  e.g. `Real.exp (_ + _)` or `0 < Real.exp _`
* LeanSearch (search in plain English): https://leansearch.net
* Mathlib docs: https://leanprover-community.github.io/mathlib4_docs

In Neovim: hover a name (`K`) to see its type and docs; `gd` jumps to its definition.
-/

namespace Tutorial

#check Real.exp_pos
#check @Real.exp_lt_exp     -- `@` shows all arguments, also the implicit ones
#check @Finset.sum_div

/-! ## 4. Iff statements

`Real.exp_lt_exp : Real.exp x < Real.exp y <-> x < y`.
`.mpr` uses it right-to-left, `.mp` left-to-right. -/

example (x : Real) (h : x < 0) : Real.exp x < 1 := by
  rw [<- Real.exp_zero]     -- write 1 as exp 0
  exact Real.exp_lt_exp.mpr h

/-! ## 5. Finite sums

MPPI sums over K rollouts. In Lean: index type `Fin K` (the numbers 0..K-1), and
`Finset.univ.sum f` is the sum of `f i` over all `i`. -/

#eval (Finset.univ : Finset (Fin 4)).sum fun i => (i : Nat)   -- 0+1+2+3 = 6

example (f g : Fin 3 -> Real) :
    (Finset.univ.sum fun i => f i + g i) = Finset.univ.sum f + Finset.univ.sum g :=
  Finset.sum_add_distrib

/-! ## Exercises. Try `exact?` on each one first, then look at what it found. -/

-- Exercise 3.1
example (x : Real) : 0 < Real.exp x + 1 := by
  sorry

-- Exercise 3.2
example (x y : Real) : Real.exp (x + y) = Real.exp x * Real.exp y := by
  sorry

-- Exercise 3.3: use an iff with `.mpr`.
example (x y : Real) (h : x < y) : Real.exp x < Real.exp y := by
  sorry

-- Exercise 3.4: a sum of positive terms is positive.
-- Hint: `Finset.sum_pos` needs (1) every term positive, (2) a nonempty index set:
-- `Finset.univ_nonempty`.
example (f : Fin 3 -> Real) (h : forall i, 0 < f i) : 0 < Finset.univ.sum f := by
  sorry

end Tutorial
