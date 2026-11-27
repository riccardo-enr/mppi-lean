import Tutorial.L1Basics
import Tutorial.L4Weights
import Tutorial.L5Limits

/-!
# Solutions

Try the exercises first. Most have several valid proofs; these are one choice each.
-/

namespace Tutorial

open Finset Filter

/-! ## Lesson 1 -/

example : double 5 = 10 := rfl

example (a b : Nat) : double (a + b) = double a + double b := by
  unfold double
  ring

example (x : Real) : cost x 0 = x ^ 2 := by
  unfold cost
  ring

-- 1.4: `cost 1 : Real -> Real`. Giving one argument returns the function of the other one.
#check cost 1

/-! ## Lesson 2 -/

example (P Q R : Prop) (hpq : P -> Q) (hqr : Q -> R) : P -> R := by
  intro hp
  exact hqr (hpq hp)

example (P Q : Prop) : P \/ Q -> Q \/ P := by
  intro h
  rcases h with hp | hq
  . right
    exact hp
  . left
    exact hq

example : exists x : Real, x ^ 2 = 4 := by
  use 2
  norm_num

example (x y : Real) (h1 : x + y = 3) (h2 : x - y = 1) : x = 2 := by
  linarith

example (a b : Real) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

example (a b : Real) (ha : 0 < a) (hb : 0 < b) : 0 < a * b + a := by
  have hab : 0 < a * b := mul_pos ha hb
  linarith

/-! ## Lesson 3 -/

example (x : Real) : 0 < Real.exp x + 1 := by
  positivity

example (x y : Real) : Real.exp (x + y) = Real.exp x * Real.exp y :=
  Real.exp_add x y

example (x y : Real) (h : x < y) : Real.exp x < Real.exp y :=
  Real.exp_lt_exp.mpr h

example (f : Fin 3 -> Real) (h : forall i, 0 < f i) : 0 < Finset.univ.sum f :=
  Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty

/-! ## Lesson 4 -/

variable {Idx : Type*} [Fintype Idx]

example [Nonempty Idx] (lam : Real) (S : Idx -> Real) (i : Idx) : 0 < w lam S i := by
  unfold w
  exact div_pos (Real.exp_pos _) (Z_pos lam S)

example [Nonempty Idx] (lam : Real) (S : Idx -> Real) :
    (univ.sum fun i => w lam S i) = 1 := by
  simp only [w]
  rw [<- sum_div, div_self (Z_pos lam S).ne']

example [Nonempty Idx] (lam : Real) (S : Idx -> Real) (i : Idx) : w lam S i <= 1 := by
  unfold w
  rw [div_le_one (Z_pos lam S)]
  exact single_le_sum (f := fun j => Real.exp (-S j / lam))
    (fun j _ => (Real.exp_pos _).le) (mem_univ i)

example [Nonempty Idx] (lam : Real) (hlam : 0 < lam) (S : Idx -> Real)
    (i j : Idx) (h : S i < S j) : w lam S j < w lam S i := by
  unfold w
  apply div_lt_div_of_pos_right _ (Z_pos lam S)
  apply Real.exp_lt_exp.mpr
  exact div_lt_div_of_pos_right (neg_lt_neg h) hlam

example (lam c : Real) (S : Idx -> Real) :
    w lam (fun i => S i - c) = w lam S := by
  funext i
  have h : forall j, Real.exp (-(S j - c) / lam) = Real.exp (-S j / lam) * Real.exp (c / lam) := by
    intro j
    rw [<- Real.exp_add]
    ring_nf
  simp only [w, h, <- sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

/-! ## Lesson 5

5.5 and 5.6 use your theorems from 5.3 to 5.5 by name, as you would. -/

example : Tendsto (fun x : Real => 2 * x + 3) (nhds 0) (nhds 3) := by
  have h := ((tendsto_id (x := nhds (0 : Real))).const_mul 2).add
    (tendsto_const_nhds (x := (3 : Real)))
  simpa using h

example {d : Real} (hd : 0 < d) :
    Tendsto (fun lam => -d / lam) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
  have h := tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_of_pos hd)
  refine h.congr fun lam => ?_
  simp [div_eq_mul_inv]

example {d : Real} (hd : 0 < d) :
    Tendsto (fun lam => Real.exp (-d / lam)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_div_atBot hd)

example (lam : Real) (S : Idx -> Real) (i j : Idx) :
    MppiLean.weights lam S j <= Real.exp (-(S j - S i) / lam) := by
  have hZ : Real.exp (-S i / lam) <= univ.sum fun k => Real.exp (-S k / lam) :=
    single_le_sum (f := fun k => Real.exp (-S k / lam)) (fun k _ => (Real.exp_pos _).le)
      (mem_univ i)
  calc MppiLean.weights lam S j
      <= Real.exp (-S j / lam) / Real.exp (-S i / lam) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ
    _ = Real.exp (-(S j - S i) / lam) := by
        rw [<- Real.exp_sub]
        ring_nf

example (S : Idx -> Real) {i j : Idx} (h : S i < S j) :
    Tendsto (fun lam => MppiLean.weights lam S j) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_exp_neg_div (sub_pos.mpr h))
    (fun lam => (MppiLean.weights_pos lam S j).le) (fun lam => weight_le_exp_gap lam S i j)

example (S : Idx -> Real) {i : Idx} (h : forall j, Ne j i -> S i < S j) :
    Tendsto (fun lam => MppiLean.weights lam S i) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  classical
  have : Nonempty Idx := ⟨i⟩
  have hsum : forall lam, MppiLean.weights lam S i
      = 1 - (univ.erase i).sum fun j => MppiLean.weights lam S j := by
    intro lam
    rw [<- MppiLean.sum_weights lam S, <- add_sum_erase _ _ (mem_univ i), add_sub_cancel_right]
  have hrest : Tendsto (fun lam => (univ.erase i).sum fun j => MppiLean.weights lam S j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using tendsto_finsetSum (univ.erase i)
      (fun j hj => weight_tendsto_zero S (h j (ne_of_mem_erase hj)))
  have h1 := (tendsto_const_nhds (x := (1 : Real))).sub hrest
  rw [sub_zero] at h1
  exact h1.congr fun lam => (hsum lam).symm

end Tutorial
