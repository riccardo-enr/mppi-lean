/-
Copyright (c) 2026 Riccardo Enrico. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Enrico
-/
import MppiLean.Weights

/-!
# Low-temperature limit of the MPPI weights

As the temperature `lam` goes to `0+`, the MPPI weights concentrate on the cheapest rollout.
This file treats a unique minimizer `i` (`S i < S j` for every `j != i`):
`weights lam S i -> 1` and `weights lam S j -> 0` for every `j != i`.
-/

namespace MppiLean

open Finset Filter

variable {Idx : Type*} [Fintype Idx]

/-- For `d > 0`, `exp (-d / lam) -> 0` as `lam -> 0+`. -/
lemma tendsto_exp_neg_div_nhdsGT {d : Real} (hd : 0 < d) :
    Tendsto (fun lam => Real.exp (-d / lam)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h : Tendsto (fun lam : Real => -d * Inv.inv lam) (nhdsWithin 0 (Set.Ioi 0)) atBot :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_of_pos hd)
  refine (Real.tendsto_exp_atBot.comp h).congr fun lam => ?_
  simp [div_eq_mul_inv]

/-- A weight is at most its ratio to any other rollout's weight:
`weights lam S j <= exp (-(S j - S i) / lam)`, for any `lam`. -/
lemma weights_le_exp_sub (lam : Real) (S : Idx -> Real) (i j : Idx) :
    weights lam S j <= Real.exp (-(S j - S i) / lam) := by
  have hZ : Real.exp (-S i / lam) <= univ.sum fun k => Real.exp (-S k / lam) :=
    single_le_sum (f := fun k => Real.exp (-S k / lam)) (fun k _ => (Real.exp_pos _).le)
      (mem_univ i)
  calc weights lam S j
      <= Real.exp (-S j / lam) / Real.exp (-S i / lam) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ
    _ = Real.exp (-(S j - S i) / lam) := by
        rw [<- Real.exp_sub]
        ring_nf

/-- A rollout that is strictly more expensive than some other rollout gets weight `-> 0`
as `lam -> 0+`. -/
theorem tendsto_weights_zero (S : Idx -> Real) {i j : Idx} (h : S i < S j) :
    Tendsto (fun lam => weights lam S j) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_exp_neg_div_nhdsGT (sub_pos.mpr h))
    (fun lam => (weights_pos lam S j).le) (fun lam => weights_le_exp_sub lam S i j)

/-- The unique cheapest rollout gets weight `-> 1` as `lam -> 0+`. -/
theorem tendsto_weights_one (S : Idx -> Real) {i : Idx} (h : forall j, Ne j i -> S i < S j) :
    Tendsto (fun lam => weights lam S i) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  classical
  have : Nonempty Idx := ⟨i⟩
  have hsum : forall lam, weights lam S i = 1 - (univ.erase i).sum fun j => weights lam S j := by
    intro lam
    rw [<- sum_weights lam S, <- add_sum_erase _ _ (mem_univ i), add_sub_cancel_right]
  have hrest : Tendsto (fun lam => (univ.erase i).sum fun j => weights lam S j) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using tendsto_finsetSum (univ.erase i)
      (fun j hj => tendsto_weights_zero S (h j (ne_of_mem_erase hj)))
  have h1 := (tendsto_const_nhds (x := (1 : Real))).sub hrest
  rw [sub_zero] at h1
  exact h1.congr fun lam => (hsum lam).symm

end MppiLean
