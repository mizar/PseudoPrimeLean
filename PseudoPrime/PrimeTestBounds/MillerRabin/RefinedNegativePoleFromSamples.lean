/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleMassCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleMassCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate
import all PseudoPrime.Analysis.IntegerIntervals
import Mathlib.Tactic.Ring

/-! # Reuse of the weighted sample sum for the negative Laplace moment -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At the negative half-weight, the normalized pole sum is the interior
sample sum times the weight of the first interior vertex. -/
private theorem refined_pole_neg_weight_eq :
    refinedSplineExpSum (-(1 / 2)) =
      Real.exp (13 / 8) * Real.exp (-(1 / 20480)) * refinedSampleWeight 0 289279 /
        (10240 * 10 ^ 15) := by
  unfold refinedSplineExpSum refinedSampleWeight
  rw [show (289281 : ℕ) = 289280 + 1 from rfl, Finset.sum_range_succ]
  rw [refined_spline_end_zero, Int.cast_zero, zero_mul, add_zero]
  rw [show (289280 : ℕ) = 289279 + 1 from rfl, Finset.sum_range_succ']
  rw [refined_spline_start_zero, Int.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  apply congrArg (fun x : ℝ ↦ x / (10240 * 10 ^ 15))
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.zero_add, ← mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  rw [show
      (13 / 8 : ℝ) + -(1 / 20480) + (j : ℝ) * -(1 / 20480) =
        -(1 / 2) * (((j + 1 : ℕ) : ℝ) / 10240 - 13 / 4)
      by
      rw [Nat.cast_add, Nat.cast_one]; ring]
  exact mul_comm _ _

public section

/-- The certified interior sample interval already suffices for the
negative half-weight required by the correlation pole. -/
theorem refined_negative_pole_of_sample_ticks
    (h :
      Analysis.IntegerInterval.Contains
        ⟨40030169571013607249714148986365615983982503830158237744643,
          40030169571013607249714148986365616142102120091431907413057⟩
        refinedMassScale (refinedSampleWeight 0 289279)) :
    (1.98514 : ℝ) ≤ refinedSplineExpSum (-(1 / 2)) := by
  have hs : (4003016957101360724 : ℝ) ≤ refinedSampleWeight 0 289279 := by
    refine le_trans ?_ h.1
    norm_num only [refinedMassScale, Int.cast_pow, Int.cast_ofNat]
  have hq : (0.999951 : ℝ) ≤ Real.exp (-(1 / 20480)) := by
    refine le_trans ?_ refined_mass_ratio_contains.1
    norm_num only [refinedMassRatio, refinedMassScale, Int.cast_pow, Int.cast_ofNat]
  have he : (2.253534 : ℝ) ≤ Real.exp (13 / 16) := by
    have h' := (refined_pole_half_first_contains false).1
    change
      ((225353478721320854485 : ℤ) : ℝ) / refinedPoleScale ≤ Real.exp (-(1 / 2) * (-13 / 8)) at h'
    rw [show (-(1 / 2) * (-13 / 8) : ℝ) = 13 / 16 by norm_num only] at h'
    refine le_trans ?_ h'
    norm_num only [refinedPoleScale, Int.cast_pow, Int.cast_ofNat]
  have he2 : (2.253534 * 2.253534 : ℝ) ≤ Real.exp (13 / 8) := by
    rw [show (13 / 8 : ℝ) = 13 / 16 + 13 / 16 by norm_num only, Real.exp_add]
    exact mul_le_mul he he (by norm_num only) (Real.exp_pos _).le
  have hs0 : (0 : ℝ) ≤ 4003016957101360724 := by norm_num only
  have hd : (0 : ℝ) ≤ 10240 * 10 ^ 15 := by norm_num only
  have hprod := mul_le_mul he2 hq (by norm_num only : (0 : ℝ) ≤ 0.999951) (Real.exp_pos _).le
  calc
    _ ≤ (2.253534 * 2.253534 * 0.999951 * 4003016957101360724 : ℝ) / (10240 * 10 ^ 15) := by
      norm_num only
    _ ≤ _ := by
      rw [refined_pole_neg_weight_eq]
      exact
        div_le_div_of_nonneg_right
          (mul_le_mul hprod hs hs0 (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le) hd

end

end PseudoPrime.PrimeTestBounds.MillerRabin
