import Mathlib

/-!
# Lesson 4: the MPPI weights

You now re-prove the facts in `MppiLean/Weights.lean` yourself, plus two new ones.

MPPI samples K rollouts with costs `S i`. With temperature `lam`, rollout `i` gets weight

  w i = exp (-S i / lam) / Z,   Z = sum_j exp (-S j / lam)

(`lam` because `λ` is a Lean keyword.) The index type `Idx` is any finite type, e.g. `Fin K`.
-/

namespace Tutorial

open Finset

variable {Idx : Type*} [Fintype Idx]

noncomputable def w (lam : Real) (S : Idx -> Real) (i : Idx) : Real :=
  Real.exp (-S i / lam) / univ.sum fun j => Real.exp (-S j / lam)

/-- Worked: the normalizer `Z` is positive when there is at least one rollout. -/
lemma Z_pos [Nonempty Idx] (lam : Real) (S : Idx -> Real) :
    0 < univ.sum fun j => Real.exp (-S j / lam) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-! ## Exercises -/

-- Exercise 4.1: weights are positive.
-- Hints: `unfold w`; `div_pos`; `Real.exp_pos`; `Z_pos lam S`.
theorem w_pos [Nonempty Idx] (lam : Real) (S : Idx -> Real) (i : Idx) : 0 < w lam S i := by
  sorry

-- Exercise 4.2: weights sum to one.
-- Hints: `simp only [w]`, then `rw [<- sum_div]` pulls the common `/ Z` out of the sum,
-- then `div_self` needs `Z != 0`: `(Z_pos lam S).ne'`.
theorem sum_w [Nonempty Idx] (lam : Real) (S : Idx -> Real) :
    (univ.sum fun i => w lam S i) = 1 := by
  sorry

-- Exercise 4.3: every weight is at most one.
-- Hints: `div_le_one (Z_pos lam S)` turns the goal into `numerator <= Z`;
-- `single_le_sum` says one term of a nonnegative sum is <= the sum.
-- (`intro j _` and `(Real.exp_pos _).le` give the nonnegativity.)
theorem w_le_one [Nonempty Idx] (lam : Real) (S : Idx -> Real) (i : Idx) : w lam S i <= 1 := by
  sorry

-- Exercise 4.4: a cheaper rollout gets a larger weight (needs `lam > 0`).
-- Plan: unfold `w`; the denominators are the same, so compare numerators
--   (`div_lt_div_of_pos_right`), then use that exp is monotone (`Real.exp_lt_exp.mpr`),
--   then `-S j / lam < -S i / lam` (`div_lt_div_of_pos_right` again, and `neg_lt_neg`).
-- If a name does not fit, try `exact?` / `apply?` on the subgoal.
theorem w_lt_of_cost_lt [Nonempty Idx] (lam : Real) (hlam : 0 < lam) (S : Idx -> Real)
    (i j : Idx) (h : S i < S j) : w lam S j < w lam S i := by
  sorry

-- Exercise 4.5 (challenge): shifting all costs by `c` does not change the weights.
-- Plan: `funext i`; prove the helper
--   `forall j, exp (-(S j - c) / lam) = exp (-S j / lam) * exp (c / lam)`
-- (`rw [<- Real.exp_add]`, then `ring_nf`), rewrite with it (`simp only [w, h, <- sum_mul]`),
-- then cancel the common factor (`mul_div_mul_right`).
theorem w_sub_const (lam c : Real) (S : Idx -> Real) :
    w lam (fun i => S i - c) = w lam S := by
  sorry

end Tutorial
