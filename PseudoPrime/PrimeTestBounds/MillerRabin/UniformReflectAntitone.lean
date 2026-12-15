/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleDualSigns
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Monotonicity of reflected sixth-pole prefix weights -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The fifth power times the decreasing exponential is nonincreasing
from five onward, by the sign of its derivative. -/
public theorem fifth_exp_antitone : AntitoneOn (fun t : ℝ ↦ t ^ 5 * Real.exp (-t)) (Set.Ici 5) := by
  have hd (t : ℝ) :=
    (hasDerivAt_pow 5 t).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun t _ ↦ (hd t).continuousAt.continuousWithinAt
  · exact fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 5 ≤ t := interior_subset ht
    change deriv ((fun x : ℝ ↦ x ^ 5) * Real.exp ∘ Neg.neg) t ≤ 0
    rw [(hd t).deriv]
    change 5 * t ^ 4 * Real.exp (-t) + t ^ 5 * (Real.exp (-t) * -1) ≤ 0
    have h :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht')
        (mul_nonneg (pow_nonneg ((by norm_num only : (0 : ℝ) ≤ 5).trans ht') 4)
          (Real.exp_pos (-t)).le)
    convert h using 1
    ring

/-- Rewrite a reflected weight as a positive multiple of the fifth
exponential profile at its logarithmic argument. -/
private theorem refined_dual_profile {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    let t := (27 / 25 : ℝ) * (21 / 8 + Real.log x + Real.log n)
    refinedDualWeight x n =
      (ArithmeticFunction.vonMangoldt n / Real.sqrt n / 120) * (t ^ 5 * Real.exp (-t)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnx := one_le_mul_of_one_le_of_one_le hn1 hx
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  dsimp only [refinedDualWeight]
  rw [refined_conductor_profile hnx, Real.rpow_def_of_pos (mul_pos hn0 hx0),
    mul_assoc ((27 / 25 : ℝ) ^ 5 / 120), ← Real.exp_add, Real.log_mul hn0.ne' hx0.ne']
  have he :
    -((27 / 25 : ℝ) * (21 / 8)) + (Real.log n + Real.log x) * -(27 / 25 : ℝ) =
      -((27 / 25 : ℝ) * (21 / 8 + Real.log x + Real.log n)) := by
    ring
  rw [he]
  ring

/-- Every reflected Mangoldt weight is nonincreasing in the cutoff for
cutoffs at least 625 and positive indices. -/
public theorem refined_dual_antitone {n : ℕ} (hn : 1 ≤ n) :
    AntitoneOn (fun x : ℝ ↦ refinedDualWeight x n) (Set.Ici 625) := by
  have hl : (6 : ℝ) ≤ Real.log 625 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck 625 10 32 6 7 = true by decide +kernel)).1
    simpa only [Rat.cast_ofNat] using h
  intro x hx y hy hxy
  have hx' : (625 : ℝ) ≤ x := hx
  have hy' : (625 : ℝ) ≤ y := hy
  have hx1 : 1 ≤ x := (by norm_num only : (1 : ℝ) ≤ 625).trans hx'
  have hy1 : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 625).trans hy'
  have hlog := Real.log_le_log (zero_lt_one.trans_le hx1) hxy
  have hxn := hl.trans (Real.log_le_log (by norm_num only) hx')
  have hyn := hl.trans (Real.log_le_log (by norm_num only) hy')
  have hn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  dsimp only
  rw [refined_dual_profile hy1 hn, refined_dual_profile hx1 hn]
  have h :=
    fifth_exp_antitone
      (show (5 : ℝ) ≤ (27 / 25 : ℝ) * (21 / 8 + Real.log x + Real.log n) by
        linarith only [hxn, hn0])
      (show (5 : ℝ) ≤ (27 / 25 : ℝ) * (21 / 8 + Real.log y + Real.log n) by
        linarith only [hyn, hn0])
      (by linarith only [hlog])
  exact
    mul_le_mul_of_nonneg_left h
      (div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
        (by norm_num only))

/-- The finite reflected sum at the right endpoint bounds the reflected
sum below at every earlier cutoff in the analytic interval. -/
public theorem refined_dual_prefix_le {x y : ℝ} (hx : 625 ≤ x) (hxy : x ≤ y) :
    (∑ n ∈ Finset.Ioc 0 31, refinedDualWeight y n) ≤
      ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight x n := by
  apply Finset.sum_le_sum
  intro n hn
  exact refined_dual_antitone (Nat.succ_le_of_lt (Finset.mem_Ioc.mp hn).1) hx (hx.trans hxy) hxy

end PseudoPrime.PrimeTestBounds.MillerRabin
