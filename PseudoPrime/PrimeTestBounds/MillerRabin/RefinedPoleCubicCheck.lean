/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPoleDecayLower
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPolePackedEval
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPoleDecayLower
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPolePackedEval
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleGroups
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedInputCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedConvolution
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineHeightBounds

/-! # Check positive pole moments directly from packed sample windows -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Supply the real sample corresponding to the decoded digit of a checked window. -/
private theorem pole_packed_row_contains {bits start len j : ℕ}
    (hbits : refinedDigitWindow refinedBinaryInput start len = bits) (hend : start + len ≤ 289279)
    (hj : j < len) :
    (polePackedRow bits j).Contains refinedPoleScale (refinedSplineSample (start + j + 1)) := by
  have ha := (abs_le.mp (refined_spline_sample_coarse (start + j + 1))).1
  have hn : 0 ≤ refinedSplineSample (start + j + 1) + 2000000000000000 := by
    simpa only [neg_add_cancel] using add_le_add ha (le_refl (2000000000000000 : ℤ))
  rw [polePackedRow, polePoint, ← hbits, refined_digit_window_get _ _ _ _ hj,
    refined_input_digit ((Nat.add_lt_add_left hj start).trans_le hend), Int.toNat_of_nonneg hn,
    add_sub_cancel_right]
  simp only [Analysis.IntegerInterval.Contains, Int.cast_mul]
  rw [mul_div_cancel_right₀ _ (by norm_num only [refinedPoleScale, Int.cast_pow, Int.cast_ofNat])]
  exact ⟨le_rfl, le_rfl⟩

public section

/-- The positive exponential weight on an interior interval, with exponent zero
at its first sample. This is the value enclosed by the local Horner check. -/
noncomputable def refinedPoleSampleWeight (start len : ℕ) : ℝ :=
  ∑ j ∈ Finset.range len, Real.exp (1 / 20480 : ℝ) ^ j * (refinedSplineSample (start + j + 1) : ℝ)

/-- A block certificate maps any real value in the incoming interval to the
weighted local sum plus that value multiplied by the block's exponential weight. -/
def RefinedPoleCubicBlock (start len : ℕ) (incoming outgoing : Analysis.IntegerInterval) : Prop :=
  ∀ {z : ℝ},
    incoming.Contains refinedPoleScale z →
      outgoing.Contains refinedPoleScale
        (refinedPoleSampleWeight start len + Real.exp (1 / 20480 : ℝ) ^ len * z)

/-- The two endpoints determine an interval. -/
private theorem pole_interval_eq {a b : Analysis.IntegerInterval}
    (h : (a.lower, a.upper) = (b.lower, b.upper)) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- A kernel-checked packed evaluation supplies the matching real Horner block. -/
theorem refined_pole_cubic_checked {start len : ℕ} (hend : start + len ≤ 66560)
    {acc out : Analysis.IntegerInterval}
    (h :
      (let actual := refinedPoleCheckPacked start len acc
       (actual.lower, actual.upper)) =
        (out.lower, out.upper)) :
    RefinedPoleCubicBlock start len acc out := by
  intro z hz
  rw [← pole_interval_eq h]
  have hbits :
    refinedDigitWindow refinedBinaryInput start len =
      refinedDigitWindow computedSampleWord start len :=
    congrArg (fun word ↦ refinedDigitWindow word start len) refined_computed_input_eq
  have hr := refined_pole_ratio_contains true
  norm_num only [ite_true] at hr
  change (refinedPoleRatio true).Contains refinedPoleScale (Real.exp (1 / 20480)) at hr
  simpa only [refinedPoleCheckPacked, sampled_horner_eq, refinedPoleSampleWeight, samplePoint,
    polePoint, Nat.zero_add] using
    refined_mass_block_contains (by decide +kernel : 0 < refinedPoleScale) hr
      (fun j ↦ polePoint (refinedBinaryDigit (refinedDigitWindow computedSampleWord start len) j))
      (fun j ↦ (refinedSplineSample (start + j + 1) : ℝ)) 0 len
      (fun j hj ↦ by
        simpa only [Nat.zero_add, polePackedRow] using
          pole_packed_row_contains hbits (hend.trans (by decide)) hj)
      hz

/-- The real weighted sum of adjacent intervals factors at the shared endpoint. -/
private theorem refined_pole_sample_weight_append (start m n : ℕ) :
    refinedPoleSampleWeight start (m + n) =
      refinedPoleSampleWeight start m +
        Real.exp (1 / 20480 : ℝ) ^ m * refinedPoleSampleWeight (start + m) n := by
  simp only [refinedPoleSampleWeight, Finset.sum_range_add, Finset.mul_sum]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add, Nat.add_assoc start m j, mul_assoc]

/-- Compose checked adjacent blocks on the common integer interval. -/
theorem refined_pole_cubic_append {start m n : ℕ}
    {incoming middle outgoing : Analysis.IntegerInterval}
    (hl : RefinedPoleCubicBlock start m middle outgoing)
    (hr : RefinedPoleCubicBlock (start + m) n incoming middle) :
    RefinedPoleCubicBlock start (m + n) incoming outgoing := by
  intro z hz
  have h := hl (hr hz)
  simpa only [refined_pole_sample_weight_append, pow_add, mul_add, mul_assoc, add_assoc] using h

/-- Evaluate the certified cubic block at zero and apply the first positive weight. -/
theorem refined_pole_cubic_finish {out : Analysis.IntegerInterval}
    (h : RefinedPoleCubicBlock 0 66560 ⟨0, 0⟩ out)
    (htick :
      5.1794 ≤
        (0.44374731008107987184 : ℝ) ^ 2 * 1.00004882931711229829 *
            ((out.lower : ℝ) / refinedPoleScale) /
          (10240 * 10 ^ 15)) :
    5.1794 ≤ refinedPositiveCubicMoment := by
  have hz : (⟨0, 0⟩ : Analysis.IntegerInterval).Contains refinedPoleScale 0 := by
    simp only [Analysis.IntegerInterval.Contains, Int.cast_zero, zero_div, le_refl, and_self]
  have hl := (h hz).1
  simp only [mul_zero, add_zero] at hl
  have h0 : (0 : ℝ) ≤ (out.lower : ℝ) / refinedPoleScale := by
    by_contra! hneg
    have hpos : (0 : ℝ) < 0.44374731008107987184 ^ 2 * 1.00004882931711229829 := by norm_num only
    have hnegative :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos hneg)
        (by norm_num only : (0 : ℝ) < 10240 * 10 ^ 15)
    exact (not_le_of_gt (by norm_num only : (0 : ℝ) < 5.1794)) (htick.trans hnegative.le)
  have he : (0.44374731008107987184 : ℝ) ≤ Real.exp (-(13 / 16)) := by
    have hh := (refined_pole_half_first_contains true).1
    norm_num only [refinedPoleHalfFirst, refinedPoleScale, ite_true, Int.cast_pow,
      Int.cast_ofNat] at hh ⊢
    exact hh
  have hq : (1.00004882931711229829 : ℝ) ≤ Real.exp (1 / 20480) := by
    have hh := (refined_pole_ratio_contains true).1
    norm_num only [refinedPoleRatio, refinedPoleScale, ite_true, Int.cast_pow,
      Int.cast_ofNat] at hh ⊢
    exact hh
  have hf :
    (0.44374731008107987184 : ℝ) ^ 2 * 1.00004882931711229829 ≤
      Real.exp (-(13 / 8)) * Real.exp (1 / 20480) := by
    rw [show (-(13 / 8) : ℝ) = (2 : ℕ) * -(13 / 16 : ℝ) by norm_num only, Real.exp_natCast_mul]
    exact
      mul_le_mul (pow_le_pow_left₀ (by norm_num only) he 2) hq (by norm_num only)
        (pow_nonneg (Real.exp_pos _).le 2)
  refine
    htick.trans
      ((div_le_div_of_nonneg_right
            (mul_le_mul hf hl h0 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
            (by norm_num only)).trans_eq
        ?_)
  unfold refinedPositiveCubicMoment refinedPoleSampleWeight
  rw [Finset.mul_sum]
  apply congrArg (fun v : ℝ ↦ v / (10240 * 10 ^ 15))
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  have hj :
    (1 / 2 : ℝ) * (((j + 1 : ℕ) : ℝ) / 10240 - 13 / 4) =
      -(13 / 8) + 1 / 20480 + (j : ℝ) * (1 / 20480) := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [hj, Real.exp_add, Real.exp_add, Real.exp_natCast_mul, Nat.zero_add]
  ring

end

end PseudoPrime.PrimeTestBounds.MillerRabin
