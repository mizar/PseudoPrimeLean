/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortCutoff
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK131Witness
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK131TailWitness
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK131EulerTail
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianThroughMiddle
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGapClosure
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTransition

/-! # Affine uniform witnesses and the final fixed coefficient bounds -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A tangent to log at a positive reference height controls the correction
above that height. Enlarging the slope to 1/a simplifies the two polynomial checks. -/
private theorem fixedShort_tangent {a L : ℝ} (ha : 0 < a) (hl : a ≤ L) :
    Real.log (1 + L / 5.569) ≤ Real.log (1 + a / 5.569) + (L - a) / a := by
  have hb : (0 : ℝ) < 5.569 := by norm_num only
  have hx := add_pos one_pos (div_pos ha hb)
  have hy := add_pos one_pos (div_pos (ha.trans_le hl) hb)
  have ht := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at ht
  have hu : (1 + L / 5.569) / (1 + a / 5.569) ≤ L / a := by
    rw [div_le_div_iff₀ hx ha, show (5.569 : ℝ) = 5569 / 1000 by norm_num only]
    linarith only [hl]
  rw [sub_div, div_self ha.ne']
  linarith only [ht, hu]

/-- Multiplying the log correction by the squared height cancels a denominator.
Use this identity to compare squared affine bounds against the new cutoff. -/
private theorem fixedShort_main {L : ℝ} (hl : 0 < L) :
    0.2713 * L ^ 2 - 2.888 * L * Real.log (1 + L / 5.569) ≤ fixedShortCutoff L := by
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  unfold fixedShortCoeff
  rw [mul_sub, ← mul_assoc (L ^ 2) (2.888 / L), sq, mul_assoc L L (2.888 / L),
    mul_div_cancel₀ _ hl.ne']
  exact le_of_eq (by ring)

/-- From log height 6000 the affine radius with offset 123 / 10 fits the
corrected cutoff. The tangent estimate leaves a positive quadratic. -/
private theorem affine_from_6000 {L : ℝ} (hl : 6000 ≤ L) :
    (519674 / 1000000 * L - 123 / 10) ^ 2 ≤ fixedShortCutoff L := by
  have hp : 0 < L := by linarith only [hl]
  have he :=
    (Analysis.rationalLogIntervalCheck_sound
        (show
          Analysis.rationalLogIntervalCheck (1 + 6000 / (5569 / 1000)) 10 16 0 (6984 / 1000) = true
          from by decide +kernel)).2
  simp only [Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] at he
  rw [show (5569 / 1000 : ℝ) = 5.569 by norm_num only] at he
  have ht := (fixedShort_tangent (by norm_num only) hl).trans (add_le_add_left he _)
  apply le_trans _ (fixedShort_main hp)
  linarith only [mul_le_mul_of_nonneg_left ht hp.le, sq_nonneg (L - 6000), hl]

/-- From log height 11000 the affine radius with offset 8 fits the
corrected cutoff. The tangent estimate leaves a positive quadratic. -/
private theorem affine_from_11000 {L : ℝ} (hl : 11000 ≤ L) :
    (519674 / 1000000 * L - 8) ^ 2 ≤ fixedShortCutoff L := by
  have hp : 0 < L := by linarith only [hl]
  have he :=
    (Analysis.rationalLogIntervalCheck_sound
        (show
          Analysis.rationalLogIntervalCheck (1 + 11000 / (5569 / 1000)) 11 16 0 (7589 / 1000) = true
          from by decide +kernel)).2
  simp only [Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] at he
  rw [show (5569 / 1000 : ℝ) = 5.569 by norm_num only] at he
  have ht := (fixedShort_tangent (by norm_num only) hl).trans (add_le_add_left he _)
  apply le_trans _ (fixedShort_main hp)
  linarith only [mul_le_mul_of_nonneg_left ht hp.le, sq_nonneg (L - 11000), hl]

/-- The uniform Gaussian witness covers the gap between the two interpolated
ranges. For the remaining composites use the nonuniform quarter estimate. -/
theorem fixedShort_6000_8000 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hl : 6000 ≤ Real.log n)
    (hr : Real.log n ≤ 8000) : HasRejectingPrime n (fixedShortCutoff (Real.log n)) := by
  by_cases hu : UniformKorseltTriple n
  · exact
      (uniform_k131_gaussian_witness hn ho hu hg ⟨by linarith only [hl], hr⟩).mono
        (affine_from_6000 hl)
  exact fixedShort_nonuniform hn ho hc hg hu (by linarith only [hl])

/-- The final two constant-coefficient estimates provide witnesses from
log height 16044 onwards. Check each coefficient at its first height. -/
theorem fixedShort_from_16044 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hl : 16044 ≤ Real.log n) :
    HasRejectingPrime n (fixedShortCutoff (Real.log n)) := by
  rcases le_total (Real.log n) 59637 with h | h
  · have he :=
      fixedShortCoeff_from (a := 16044) (c := 134933 / 500000) (by decide +kernel)
        (by simpa only [Rat.cast_ofNat] using hl : ((16044 : ℚ) : ℝ) ≤ Real.log n) 11
        (by decide +kernel)
    simp only [Rat.cast_div, Rat.cast_ofNat] at he
    exact (witness_269866_to59637 hn ho hc hg h).fixedShort (he.trans (le_max_right _ _))
  have he :=
    fixedShortCoeff_from (a := 59637) (c := 27006127589021 / 100000000000000) (by decide +kernel)
      (by simpa only [Rat.cast_ofNat] using h : ((59637 : ℚ) : ℝ) ≤ Real.log n) 13
      (by decide +kernel)
  simp only [Rat.cast_div, Rat.cast_ofNat] at he
  obtain ⟨p, hp, hb, hf⟩ := refined_global_witness_27006127589021 hg hn ho hc (by linarith only [h])
  have hw : HasRejectingPrime n (max 2 (0.27006127589021 * Real.log n ^ 2)) :=
    ⟨p, hp, hb.le.trans (le_max_right _ _), hf⟩
  exact hw.fixedShort (le_trans (by linarith only [he]) (le_max_right _ _))

/-- The second affine radius bridges the last interpolation band to the
constant bounds. Hence every odd composite of log height at least 11000
has a prime witness at the corrected cutoff under GRH. -/
theorem fixedShort_from_11000 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hl : 11000 ≤ Real.log n) :
    HasRejectingPrime n (fixedShortCutoff (Real.log n)) := by
  rcases le_total 16044 (Real.log n) with h | h
  · exact fixedShort_from_16044 hn ho hc hg h
  by_cases hu : UniformKorseltTriple n
  · exact
      (uniform_k131_tail_affine_witness hn ho hu hg
            ⟨by linarith only [hl], by linarith only [h]⟩).mono
        (affine_from_11000 hl)
  exact fixedShort_nonuniform hn ho hc hg hu (by linarith only [hl])

end PseudoPrime.PrimeTestBounds.MillerRabin
