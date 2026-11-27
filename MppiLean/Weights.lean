/-
Copyright (c) 2026 Riccardo Enrico. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Enrico
-/
import Mathlib

/-!
# MPPI importance-sampling weights

For rollout costs `S : Idx -> Real` and temperature `lam`, the MPPI weight of rollout `i` is
`exp (-S i / lam) / sum_j exp (-S j / lam)` (a softmax of `-S / lam`).
-/

namespace MppiLean

open Finset

variable {Idx : Type*} [Fintype Idx]

/-- Normalized MPPI weight of rollout `i`. -/
noncomputable def weights (lam : Real) (S : Idx -> Real) (i : Idx) : Real :=
  Real.exp (-S i / lam) / univ.sum fun j => Real.exp (-S j / lam)

lemma partition_pos [Nonempty Idx] (lam : Real) (S : Idx -> Real) :
    0 < univ.sum fun j => Real.exp (-S j / lam) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- Every weight is strictly positive. -/
theorem weights_pos (lam : Real) (S : Idx -> Real) (i : Idx) : 0 < weights lam S i :=
  haveI : Nonempty Idx := ⟨i⟩
  div_pos (Real.exp_pos _) (partition_pos lam S)

/-- The weights sum to one. -/
theorem sum_weights [Nonempty Idx] (lam : Real) (S : Idx -> Real) :
    (univ.sum fun i => weights lam S i) = 1 := by
  simp only [weights]
  rw [<- sum_div, div_self (partition_pos lam S).ne']

/-- Subtracting a constant from every cost (e.g. the minimum cost, for numerical stability)
leaves the weights unchanged. -/
theorem weights_sub_const (lam c : Real) (S : Idx -> Real) :
    weights lam (fun i => S i - c) = weights lam S := by
  funext i
  have h : forall j, Real.exp (-(S j - c) / lam) = Real.exp (-S j / lam) * Real.exp (c / lam) := by
    intro j
    rw [<- Real.exp_add]
    ring_nf
  simp only [weights, h, <- sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

end MppiLean
