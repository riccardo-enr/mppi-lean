import MppiLean.Weights

/-!
# Lesson 5: limits, and the low-temperature limit of MPPI

You now re-prove `MppiLean/Temperature.lean`: as `lam -> 0+`, the MPPI weights concentrate on
the cheapest rollout. This lesson uses the real definitions from `MppiLean/Weights.lean`:
`weights lam S i`, `weights_pos`, `sum_weights`, `partition_pos` (all proven there).

## The math first

Let `i` be the cheapest rollout and `j` another one, with gap `d = S j - S i > 0`.
Dividing numerator and denominator of `weights lam S j` by `exp (-S i / lam)`:

  0 < weights lam S j <= exp (-S j / lam) / exp (-S i / lam) = exp (-d / lam)

because the denominator `Z` contains the term `exp (-S i / lam)`, so `Z >= exp (-S i / lam)`.
As `lam -> 0+`, `-d / lam -> -infinity`, so `exp (-d / lam) -> 0`. The weight of `j` is
squeezed between `0` and something going to `0`: it goes to `0`.
The weights sum to one, so the weight of `i` is `1 - (sum of the others) -> 1 - 0 = 1`.

## Limits in Mathlib: filters

Mathlib writes every kind of limit with one predicate:

  `Tendsto f F G`  :  "when the input is F-close, the output `f x` is G-close"

where `F` and `G` are *filters*: a filter is a way to say "close to something". The ones you need:

| filter                          | meaning                          | textbook        |
|---------------------------------|----------------------------------|-----------------|
| `nhds a`                        | close to `a`                     | `x -> a`        |
| `nhdsWithin a (Set.Ioi a)`      | close to `a`, and `x > a`        | `x -> a+`       |
| `atTop`                         | large                            | `x -> +infinity`|
| `atBot`                         | very negative                    | `x -> -infinity`|

So `Tendsto (fun lam => exp (-d / lam)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)` is
"`exp (-d / lam) -> 0` as `lam -> 0+`". (`Set.Ioi 0` is the open interval `(0, infinity)`.)

The infoview prints these with Unicode notation (`𝓝 a`, `𝓝[>] a`). Same thing.

## The toolbox

You almost never unfold the definition of `Tendsto`. You build limits from pieces:

| lemma                                      | says                                                    |
|--------------------------------------------|---------------------------------------------------------|
| `tendsto_const_nhds`                       | a constant function tends to its value                  |
| `tendsto_id`                               | `x -> a` implies `x -> a` (the identity)                |
| `hf.add hg`, `hf.sub hg`, `hf.mul hg`      | limit of a sum / difference / product                   |
| `hf.const_mul c`                           | limit of `c * f x`                                      |
| `hg.comp hf`                               | limit of `g (f x)` (chain: f lands where g has a limit) |
| `hf.congr h`                               | same limit for a function equal at every point          |
| `hf.mono_left h`                           | shrink the input filter (`h : F' <= F`)                 |
| `tendsto_inv_nhdsGT_zero`                  | `1 / x -> +infinity` as `x -> 0+`                       |
| `hf.const_mul_atTop_of_neg hc`             | `f -> +infinity`, `c < 0`  gives  `c * f -> -infinity`  |
| `Real.tendsto_exp_atBot`                   | `exp x -> 0` as `x -> -infinity`                        |
| `tendsto_of_tendsto_of_tendsto_of_le_of_le`| squeeze theorem                                         |
| `tendsto_finsetSum`                        | limit of a finite sum is the sum of the limits          |

After `.add` & co. the limit point is often written as `0 + 1` instead of `1`;
`simpa using h` cleans it up and closes the goal.
-/

namespace Tutorial

open Finset Filter MppiLean

variable {Idx : Type*} [Fintype Idx]

/-! ## Worked examples. Step through each one with the infoview open. -/

-- A constant tends to itself.
example (c : Real) : Tendsto (fun _ : Real => c) (nhds 0) (nhds c) :=
  tendsto_const_nhds

-- Sum of two limits: `x -> 0` and `1 -> 1`, so `x + 1 -> 0 + 1`. `simpa` turns `0 + 1` into `1`.
example : Tendsto (fun x : Real => x + 1) (nhds 0) (nhds 1) := by
  have h := (tendsto_id (x := nhds (0 : Real))).add (tendsto_const_nhds (x := (1 : Real)))
  simpa using h

-- A limit as `x -> 0` is also a limit as `x -> 0+` (fewer points to check).
example : Tendsto (fun x : Real => x + 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h := (tendsto_id (x := nhds (0 : Real))).add (tendsto_const_nhds (x := (1 : Real)))
  simp only [id, zero_add] at h
  exact h.mono_left nhdsWithin_le_nhds

-- Composition: `exp (-x) -> 0` as `x -> +infinity`. Inner: `-x -> -infinity`
-- (`tendsto_neg_atTop_atBot`); outer: `exp y -> 0` as `y -> -infinity`. `g.comp f` = "g after f".
example : Tendsto (fun x : Real => Real.exp (-x)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

-- `1 / x -> +infinity` as `x -> 0+`. Mathlib states it with `x⁻¹`; `simpa` converts `1 / x`.
example : Tendsto (fun x : Real => 1 / x) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  simpa using tendsto_inv_nhdsGT_zero

-- Squeeze: if `0 <= f x <= g x` everywhere and `g -> 0`, then `f -> 0`.
-- Arguments: lower limit, upper limit, lower bound, upper bound.
example (f g : Real -> Real) (h0 : forall x, 0 <= f x) (hfg : forall x, f x <= g x)
    (hg : Tendsto g (nhds 0) (nhds 0)) : Tendsto f (nhds 0) (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg h0 hfg

/-! ## Exercises -/

-- Exercise 5.1: warm-up. Hint: like the second worked example,
-- with `(tendsto_id (x := nhds (0 : Real))).const_mul 2` for the `2 * x` part.
example : Tendsto (fun x : Real => 2 * x + 3) (nhds 0) (nhds 3) := by
  sorry

-- Exercise 5.2: `-d / lam -> -infinity` as `lam -> 0+`, for `d > 0`.
-- Plan: `have h := tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_of_pos hd)`
-- gives the limit of `fun lam => -d * lam⁻¹`. Move it to `-d / lam` with
-- `refine h.congr fun lam => ?_` and close the pointwise goal with `simp [div_eq_mul_inv]`.
theorem tendsto_neg_div_atBot {d : Real} (hd : 0 < d) :
    Tendsto (fun lam => -d / lam) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
  sorry

-- Exercise 5.3: `exp (-d / lam) -> 0` as `lam -> 0+`. One line: compose 5.2 with
-- `Real.tendsto_exp_atBot` (which one goes in front of `.comp`?).
theorem tendsto_exp_neg_div {d : Real} (hd : 0 < d) :
    Tendsto (fun lam => Real.exp (-d / lam)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  sorry

-- Exercise 5.4: the bound from "The math first". Holds for every `lam`.
-- Plan:
--   1. `have hZ : exp (-S i / lam) <= univ.sum fun k => exp (-S k / lam)` from `single_le_sum`
--      (as in Exercise 4.3; you need `(f := fun k => Real.exp (-S k / lam))`).
--   2. `calc weights lam S j <= exp (-S j / lam) / exp (-S i / lam) := ?_
--        _ = exp (-(S j - S i) / lam) := ?_`
--   3. First step: a bigger denominator gives a smaller fraction: `div_le_div_of_nonneg_left`.
--      Second step: `rw [<- Real.exp_sub]`, then `ring_nf`.
theorem weight_le_exp_gap (lam : Real) (S : Idx -> Real) (i j : Idx) :
    weights lam S j <= Real.exp (-(S j - S i) / lam) := by
  sorry

-- Exercise 5.5: a strictly more expensive rollout gets weight -> 0. Squeeze it between
-- `0` (lower bound: `weights_pos`) and 5.4 (upper bound), using 5.3 with `d = S j - S i`
-- (`sub_pos.mpr h : 0 < S j - S i`).
theorem weight_tendsto_zero (S : Idx -> Real) {i j : Idx} (h : S i < S j) :
    Tendsto (fun lam => weights lam S j) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  sorry

-- Exercise 5.6 (challenge): the unique cheapest rollout gets weight -> 1.
-- Plan:
--   * `classical` (needed to talk about `univ.erase i`) and `have : Nonempty Idx := ⟨i⟩`.
--   * `hsum : forall lam, weights lam S i = 1 - (univ.erase i).sum fun j => weights lam S j`
--     from `sum_weights`, `add_sum_erase _ _ (mem_univ i)` and `add_sub_cancel_right`.
--   * `hrest`: the sum over `univ.erase i` tends to `0`: `tendsto_finsetSum` with 5.5
--     (`ne_of_mem_erase hj : j != i`), closed by `simpa using ...`.
--   * `1 - (that sum) -> 1 - 0`: `tendsto_const_nhds.sub hrest`, fix `1 - 0` with `sub_zero`,
--     and finish with `.congr` and `hsum`.
theorem weight_tendsto_one (S : Idx -> Real) {i : Idx} (h : forall j, Ne j i -> S i < S j) :
    Tendsto (fun lam => weights lam S i) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  sorry

end Tutorial
