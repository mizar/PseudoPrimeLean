/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.PrimePolynomialHybrid
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # A numerical bound for the prime-power Euler contribution -/

public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

/-- The reciprocal power series in the Euler tail has total mass at most three.
Separate the terms at zero and one and integrate the decreasing tail. -/
private theorem reciprocal_three_halves_sum_le : (∑' j : ℕ, ((j : ℝ) ^ (3 / 2 : ℝ))⁻¹) ≤ 3 := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-(3 / 2) : ℝ)
  have hanti : AntitoneOn f (Set.Ici (1 : ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha) hab (by norm_num only)
  have hi : MeasureTheory.IntegrableOn f (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num only) zero_lt_one
  have ht :=
    AntitoneOn.tsum_comp_add_le_integral 1 (by simpa only [Nat.cast_one] using hanti)
      (by simpa only [Nat.cast_one] using hi)
      (fun t ht ↦
        Real.rpow_nonneg
          (by
            have h : (1 : ℝ) < t := by simpa only [Nat.cast_one] using Set.mem_Ioi.mp ht
            exact (zero_lt_one.trans h).le)
          _)
  have hv : (∫ x in Set.Ioi (1 : ℝ), f x) = 2 := by
    dsimp only [f]
    rw [integral_Ioi_rpow_of_lt (by norm_num only : (-(3 / 2) : ℝ) < -1) zero_lt_one]
    norm_num only [Real.one_rpow]
  have hs : Summable (fun j : ℕ ↦ f (j : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num only)
  have hseries := hs.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hseries
  norm_num only [f, Nat.cast_zero, Nat.cast_one, Real.zero_rpow, Real.one_rpow, zero_add] at hseries
  have htail : (∑' n : ℕ, (↑(n + 2) : ℝ) ^ (-(3 / 2) : ℝ)) ≤ 2 := by
    simpa only [hv, Nat.cast_one, f, Nat.add_assoc] using ht
  simp only [← Real.rpow_neg (Nat.cast_nonneg _)]
  linarith only [hseries, htail]

/-- The prime-power Euler bound is at most twelve. Bound the geometric
ratio by three quarters and its remaining Dirichlet sum by three. -/
theorem primePowerEulerBound_le_twelve : primePowerEulerBound ≤ 12 := by
  have hroot : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    apply Real.le_sqrt_of_sq_le
    norm_num only
  have hi := inv_anti₀ (by norm_num only : (0 : ℝ) < 4 / 3) hroot
  have he : Real.exp (-(3 / 4 : ℝ) * Real.log 2) ≤ 3 / 4 := by
    rw [show -(3 / 4 : ℝ) * Real.log 2 = Real.log 2 * (-(3 / 4 : ℝ)) by ring, ←
      Real.rpow_def_of_pos (by norm_num only : (0 : ℝ) < 2)]
    calc
      _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num only) (by norm_num only)
      _ = (Real.sqrt 2)⁻¹ := by rw [Real.rpow_neg (by norm_num only), Real.sqrt_eq_rpow]
      _ ≤ 3 / 4 := by
        norm_num only at hi ⊢; exact hi
  have hn : (1 / 4 : ℝ) ≤ 1 - Real.exp (-(3 / 4 : ℝ) * Real.log 2) := by linarith only [he]
  have h := inv_anti₀ (by norm_num only : (0 : ℝ) < 1 / 4) hn
  unfold primePowerEulerBound
  apply max_le (by norm_num only)
  have hnonneg : 0 ≤ (∑' j : ℕ, ((j : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    tsum_nonneg fun _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hb := mul_le_mul h reciprocal_three_halves_sum_le hnonneg (by norm_num only)
  exact hb.trans (by norm_num only)

/-- The prime-power contribution requires detector order at most eleven in
the ceiling condition. Apply the logarithmic upper bound at twelve. -/
theorem primePowerEuler_order_le : ⌈Real.log primePowerEulerBound⌉₊ ≤ 11 := by
  apply Nat.ceil_le.mpr
  have hpos : 0 < primePowerEulerBound := zero_lt_one.trans_le (le_max_left _ _)
  have hlog := Real.log_le_log hpos primePowerEulerBound_le_twelve
  have ht := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 12)
  norm_num only [Nat.cast_ofNat]
  linarith only [hlog, ht]

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
