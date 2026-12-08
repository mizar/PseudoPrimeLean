/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayGeometric
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Bound the decay part of the positive pole moment by geometric sums -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rational lower bound on the ratio of adjacent positive exponential weights. -/
private theorem pole_ratio_lower : (1.00004882931711229829 : ℝ) ≤ Real.exp (1 / 20480) := by
  have h := (refined_pole_ratio_contains true).1
  norm_num only [refinedPoleRatio, refinedPoleScale, ite_true, Int.cast_pow, Int.cast_ofNat] at h ⊢
  exact h

/-- The positive weight nearly cancels the exact decay factor at each step. -/
private theorem pole_step_ge : (1 - 1 / 10 ^ 13 : ℝ) ≤ Real.exp (1 / 20480) * (40959 / 40961) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right pole_ratio_lower (by norm_num only))
  norm_num only

/-- Bernoulli's inequality bounds every power of the combined geometric ratio
from below, so no long power of a rational is used in the certificate. -/
private theorem pole_decay_geom_lower :
    (222719 : ℝ) * (1 - 222719 / 10 ^ 13) ≤
      ∑ k ∈ Finset.range 222719, (Real.exp (1 / 20480) * (40959 / 40961)) ^ k := by
  calc
    _ = ∑ _k ∈ Finset.range 222719, (1 - 222719 / 10 ^ 13 : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num only [Nat.cast_ofNat]
    _ ≤ _ :=
      Finset.sum_le_sum fun k hk ↦ by
        have hk' : (k : ℝ) ≤ 222719 := by exact_mod_cast (Finset.mem_range.mp hk).le
        have hmul := mul_le_mul_of_nonpos_right hk' (by norm_num only : -(1 / 10 ^ 13 : ℝ) ≤ 0)
        calc
          _ ≤ 1 + (k : ℝ) * -(1 / 10 ^ 13) := by linarith only [hmul]
          _ ≤ (1 + -(1 / 10 ^ 13) : ℝ) ^ k :=
            one_add_mul_le_pow (by norm_num only : (-2 : ℝ) ≤ -(1 / 10 ^ 13)) k
          _ ≤ _ :=
            pow_le_pow_left₀ (by norm_num only) (by simpa only [sub_eq_add_neg] using pole_step_ge)
              k

/-- The sum of the positive weights bounds the accumulated rounding loss. -/
private theorem pole_decay_weights_le :
    (∑ k ∈ Finset.range 222719, Real.exp (1 / 20480) ^ k) ≤ (20480 * 3 ^ 11 : ℝ) := by
  let q := Real.exp (1 / 20480)
  let total := ∑ k ∈ Finset.range 222719, q ^ k
  have ht : 0 ≤ total := Finset.sum_nonneg (fun k _ ↦ pow_nonneg (Real.exp_pos _).le k)
  have hq : (1 / 20480 : ℝ) ≤ q - 1 := by linarith only [Real.add_one_le_exp (1 / 20480 : ℝ)]
  have hp : q ^ 222719 ≤ (3 : ℝ) ^ 11 := by
    calc
      q ^ 222719 = Real.exp ((222719 : ℕ) * (1 / 20480 : ℝ)) := (Real.exp_natCast_mul 222719 _).symm
      _ ≤ Real.exp ((11 : ℕ) * (1 : ℝ)) := Real.exp_le_exp.mpr (by norm_num only)
      _ = Real.exp 1 ^ 11 := Real.exp_natCast_mul 11 1
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 11
  have hg : total * (q - 1) = q ^ 222719 - 1 := geom_sum_mul q 222719
  have hmul : total * (1 / 20480 : ℝ) ≤ (3 : ℝ) ^ 11 :=
    ((mul_le_mul_of_nonneg_left hq ht).trans_eq hg).trans (by linarith only [hp])
  calc
    total = (total * (1 / 20480 : ℝ)) * 20480 := by ring
    _ ≤ (3 : ℝ) ^ 11 * 20480 := mul_le_mul_of_nonneg_right hmul (by norm_num only)
    _ = _ := mul_comm _ _

/-- The first decay weight factors through the already checked half-weight. -/
private theorem pole_decay_first_ge :
    ((2.25353478721320854485 : ℝ) ^ 2) * 1.00004882931711229829 ≤
      Real.exp (13 / 8) * Real.exp (1 / 20480) := by
  have he : (2.25353478721320854485 : ℝ) ≤ Real.exp (13 / 16) := by
    have h := (refined_pole_half_first_contains false).1
    norm_num only [refinedPoleHalfFirst, refinedPoleScale, Bool.false_eq_true, ite_false,
      Int.cast_pow, Int.cast_ofNat] at h ⊢
    exact h
  rw [show (13 / 8 : ℝ) = (2 : ℕ) * (13 / 16 : ℝ) by norm_num only, Real.exp_natCast_mul]
  exact
    mul_le_mul (pow_le_pow_left₀ (by norm_num only) he 2) pole_ratio_lower (by norm_num only)
      (pow_nonneg (Real.exp_pos _).le 2)

/-- The discrete pole moment after the cubic samples, at exponent `+1/2`. -/
public noncomputable def refinedPositiveDecayMoment : ℝ :=
  (∑ k ∈ Finset.range 222719,
      (refinedSplineSample (66561 + k) : ℝ) *
        Real.exp ((1 / 2) * (((66561 + k : ℕ) : ℝ) / 10240 - 13 / 4))) /
    (10240 * 10 ^ 15)

/-- Separate the positive exponential weight at the start of the decay interval. -/
private theorem positive_decay_moment_eq :
    refinedPositiveDecayMoment =
      (Real.exp (13 / 8) * Real.exp (1 / 20480)) *
          (∑ k ∈ Finset.range 222719,
            (refinedSplineSample (66561 + k) : ℝ) * Real.exp (1 / 20480) ^ k) /
        (10240 * 10 ^ 15) := by
  unfold refinedPositiveDecayMoment
  rw [Finset.mul_sum]
  apply congrArg (fun value : ℝ ↦ value / (10240 * 10 ^ 15))
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  have hs :
    (1 / 2 : ℝ) * (((66561 + k : ℕ) : ℝ) / 10240 - 13 / 4) =
      13 / 8 + 1 / 20480 + (k : ℝ) * (1 / 20480) := by
    rw [Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [hs, Real.exp_add, Real.exp_add, Real.exp_natCast_mul]
  ring

public section

/-- The positive decay tail contributes at least `33.65685` to the discrete
pole moment. The proof bounds the total effect of rounding by a geometric sum. -/
theorem refined_positive_decay_moment_lower : 33.65685 ≤ refinedPositiveDecayMoment := by
  let lower : ℝ :=
    304696347018533 * (222719 * (1 - 222719 / 10 ^ 13)) - (40961 / 4) * (20480 * 3 ^ 11)
  have hsum := refined_decay_weighted_lower (len := 222719) le_rfl (Real.exp_pos (1 / 20480)).le
  have hl :
    lower ≤
      ∑ k ∈ Finset.range 222719, (refinedSplineSample (66561 + k) : ℝ) * Real.exp (1 / 20480) ^ k :=
    (sub_le_sub (mul_le_mul_of_nonneg_left pole_decay_geom_lower (by norm_num only))
          (mul_le_mul_of_nonneg_left pole_decay_weights_le (by norm_num only))).trans
      hsum
  have hl₀ : 0 ≤ lower := by norm_num only [lower]
  rw [positive_decay_moment_eq]
  refine
    le_trans ?_
      (div_le_div_of_nonneg_right (mul_le_mul pole_decay_first_ge hl hl₀ ?_) (by norm_num only))
  · norm_num only [lower]
  · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

/-- The positive cubic contribution to the discrete pole moment, including all
66,560 interior interpolation samples. The bridge belongs to the decay part. -/
noncomputable def refinedPositiveCubicMoment : ℝ :=
  (∑ k ∈ Finset.range 66560,
      (refinedSplineSample (k + 1) : ℝ) *
        Real.exp ((1 / 2) * (((k + 1 : ℕ) : ℝ) / 10240 - 13 / 4))) /
    (10240 * 10 ^ 15)

/-- Combining the cubic and decay contributions gives a sufficient positive
moment for the pole bound when the negative moment is at least `1.98514`. -/
theorem refined_positive_pole_of_cubic (hc : 5.1794 ≤ refinedPositiveCubicMoment) :
    38.83625 ≤ refinedSplineExpSum (1 / 2) := by
  have h :
    refinedSplineExpSum (1 / 2) = refinedPositiveCubicMoment + refinedPositiveDecayMoment := by
    unfold refinedSplineExpSum refinedPositiveCubicMoment refinedPositiveDecayMoment
    rw [show (289281 : ℕ) = 289280 + 1 from rfl, Finset.sum_range_succ, refined_spline_end_zero,
      Int.cast_zero, zero_mul, add_zero, show (289280 : ℕ) = 289279 + 1 from rfl,
      Finset.sum_range_succ', refined_spline_start_zero, Int.cast_zero, zero_mul, add_zero,
      show (289279 : ℕ) = 66560 + 222719 from rfl, Finset.sum_range_add, add_div]
    simp only [Nat.add_right_comm 66560 _ 1]
  linarith only [h, hc, refined_positive_decay_moment_lower]

/-- The negative moment and the cubic part of the positive moment suffice for
the correlation pole bound, using the analytic estimate for the decay tail. -/
theorem refined_pole_lower_of_cubic (hneg : (1.98514 : ℝ) ≤ refinedSplineExpSum (-(1 / 2)))
    (hcubic : (5.1794 : ℝ) ≤ refinedPositiveCubicMoment) :
    (154.19 : ℝ) <
      2 *
        (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
            (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re :=
  (show (154.19 : ℝ) < 2 * 1.98514 * 38.83625 by norm_num only).trans_le
    (refined_correlation_pole_lower (by norm_num only) (by norm_num only) hneg
      (refined_positive_pole_of_cubic hcubic))

end

end PseudoPrime.PrimeTestBounds.MillerRabin
