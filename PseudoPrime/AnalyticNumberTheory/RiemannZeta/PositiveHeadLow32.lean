/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveZeroAbel
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Signs
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCount100RH
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleReciprocal
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Bounds
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroEnumerationCount
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An explicit lower cutoff at height 32 -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For A > 0 and a zero ρ with positive ordinate g, use the
multiplicity times max(1/g−1/A,0). Thus larger ledgers can be used
without adding contributions above A to the clamped initial term. -/
private noncomputable def clampedWeight (A : ℝ) (ρ : ℂ) : ℝ :=
  (riemannZetaZeroMultiplicity ρ : ℝ) * max (1 / ρ.im - 1 / A) 0

/-- For A > 0 on RH, the reciprocal sum minus the count over A
equals twice the sum of the nonnegative weights up to A.
Apply conjugation and use the closed upper endpoint. -/
private theorem clampedWeight_sum (hRH : RiemannHypothesis) {A : ℝ} (ha : 0 < A) :
    zeroReciprocalSum A - zeroCount A / A = 2 * ∑ ρ ∈ positiveZeros A, clampedWeight A ρ := by
  rw [reciprocal_eq_two_positive hRH ha.le, zeroCount_eq_two_positive hRH ha.le, ←
    sum_positiveZeros_eq_count hRH ha.le, mul_div_assoc, ← mul_sub, Finset.sum_div, ←
    Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro ρ hρ
  have ht := ((mem_positiveZeros ha.le).mp hρ).2.2
  rw [clampedWeight, max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le ht.1 ht.2))]
  ring

/-- For A ≤ T with A positive, extend the initial bound to the
ledger at T. All the extra terms are nonnegative. This allows
the same certified set of zeros through 100 to be reused. -/
private theorem clampedWeight_extend (hRH : RiemannHypothesis) {A T : ℝ} (ha : 0 < A)
    (hat : A ≤ T) :
    zeroReciprocalSum A - zeroCount A / A ≤ 2 * ∑ ρ ∈ positiveZeros T, clampedWeight A ρ := by
  have hs : positiveZeros A ⊆ positiveZeros T :=
    Finset.filter_subset_filter _ (zerosUpTo_mono ha.le hat)
  rw [clampedWeight_sum hRH ha]
  exact
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)))
      zero_le_two

/-- On RH the clamped reciprocal sum is nondecreasing for positive
cutoffs A ≤ T. Use the larger ledger and compare the two positive
parts term by term to cover the intermediate range up to 100. -/
theorem reciprocal_sub_count_mono (hRH : RiemannHypothesis) {A T : ℝ} (ha : 0 < A) (hat : A ≤ T) :
    zeroReciprocalSum A - zeroCount A / A ≤ zeroReciprocalSum T - zeroCount T / T := by
  apply (clampedWeight_extend hRH ha hat).trans
  rw [clampedWeight_sum hRH (ha.trans_le hat)]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  exact
    Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left
        (max_le_max (sub_le_sub_left (one_div_le_one_div_of_le ha hat) _) le_rfl)
        (Nat.cast_nonneg _)

/-- The 29 rational lower brackets are positive and the clamped
sum at height 32 over their reciprocals is at most 0.135 after
doubling. Verify the two rational comparisons in the kernel and
cast only the resulting inequalities to the real numbers. -/
private theorem clamped_lower_brackets :
    (∀ i, (0 : ℝ) < lowZero100Lower i) ∧
      2 * (∑ i, max (1 / (lowZero100Lower i : ℝ) - 1 / 32) 0) ≤ 135 / 1000 := by
  have hp : ∀ i, 0 < lowZero100Lower i := by decide +kernel
  have hs : 2 * (∑ i, max (1 / lowZero100Lower i - 1 / 32) 0) ≤ 135 / 1000 := by decide +kernel
  constructor
  · exact fun i => Rat.cast_pos.mpr (hp i)
  · simpa only [Rat.cast_mul, Rat.cast_sum, Rat.cast_max, Rat.cast_sub, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_zero] using (Rat.cast_le (K := ℝ)).mpr hs

/-- Under RH the clamped initial segment at 32 is at most 0.135.
Use the certified complete simple ledger at 100 and the rational
brackets, leaving the later phase terms unrestricted. -/
theorem reciprocal_sub_count_32 (hRH : RiemannHypothesis) :
    zeroReciprocalSum 32 - zeroCount 32 / 32 ≤ 135 / 1000 := by
  classical
  obtain ⟨g, hm, hp, hu, hz, hl, _⟩ := low_zero_100_exists
  have hc := (reciprocal_anchor_of_RH hRH).1.le
  obtain ⟨hs, hsimp⟩ := critical_zeros_complete_simple hRH hc g hm hp hu hz
  have he :=
    clampedWeight_extend hRH (show (0 : ℝ) < 32 by norm_num only)
      (show (32 : ℝ) ≤ 100 by norm_num only)
  apply he.trans
  have hw :=
    Finset.sum_le_sum_of_subset_of_nonneg (f := clampedWeight 32) hs
      (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
  apply (mul_le_mul_of_nonneg_left hw zero_le_two).trans
  rw [Finset.sum_image (critical_points_injective g hm.injective).injOn]
  apply le_trans _ clamped_lower_brackets.2
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply Finset.sum_le_sum
  intro i _
  simp only [clampedWeight, hsimp, Nat.cast_one, one_mul, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add,
    add_zero]
  exact
    max_le_max (sub_le_sub_right (one_div_le_one_div_of_le (clamped_lower_brackets.1 i) (hl i)) _)
      le_rfl

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
