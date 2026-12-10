/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LogTaylorBounds
import Mathlib.Tactic.NormNum

/-! # Cutoff bounds at coefficient 0.27 on the remaining finite interval -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The permitted normalized Chebyshev deficit at a prime cutoff `X` in
the remaining coefficient-0.27 interval. It decreases to five at the right endpoint. -/
@[expose]
public noncomputable def finite027PsiAllowance (X : ℝ) : ℝ :=
  5 + (24300000000 - X) / 1380000000

/-- A block may use the allowance at its right endpoint throughout the block. -/
public theorem finite027_psi_allowance_anti : Antitone finite027PsiAllowance := by
  intro x y h
  unfold finite027PsiAllowance
  linarith only [h]

/-- The allowance is at least five up to the final prime cutoff. -/
public theorem finite027_psi_allowance_ge {X : ℝ} (hX : X ≤ 24300000000) :
    5 ≤ finite027PsiAllowance X := by
  unfold finite027PsiAllowance
  linarith only [hX]

/-- A uniform deficit coefficient bounded by the allowance at a right
endpoint suffices for the cutoff-dependent comparison to its left. -/
public theorem finite027_deficit_le {X b c : ℝ} (hX : X ≤ b) (hc : c ≤ finite027PsiAllowance b) :
    X - finite027PsiAllowance X * Real.sqrt X ≤ X - c * Real.sqrt X :=
  sub_le_sub_left
    (mul_le_mul_of_nonneg_right (hc.trans (finite027_psi_allowance_anti hX)) (Real.sqrt_nonneg X)) X

/-- The affine rule in the prime cutoff spends no more than the surplus
obtained by retaining the input logarithm in the main-term cost. -/
public theorem finite027_psi_allowance_le {L : ℝ} (hL : L ≤ 300000) :
    finite027PsiAllowance (0.27 * L ^ 2) ≤ 5 + 0.000118 * (300000 - L) := by
  unfold finite027PsiAllowance
  nlinarith only [sq_nonneg (300000 - L), hL]

/-- A rational enclosure for the logarithm of the prime cutoff at input log 300000. -/
public theorem finite027_log_final :
    (23.913741 : ℝ) ≤ Real.log (0.27 * 300000 ^ 2) ∧ Real.log (0.27 * 300000 ^ 2) ≤ 23.914 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show
        Analysis.rationalLogIntervalCheck 24300000000 35 24 (23913741 / 1000000) (23914 / 1000) =
          true
        by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  exact h

private theorem finite027_log_first : (23.51 : ℝ) ≤ Real.log (0.27 * 245354 ^ 2) := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show
          Analysis.rationalLogIntervalCheck (406340450883 / 25) 34 18 (2351 / 100) (2352 / 100) =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  exact h

/-- The prime cutoff range for the extension beyond the Gaussian endpoint. -/
public theorem finite027_cutoff_band {L : ℝ} (hL : L ∈ Set.Icc (245354 : ℝ) 300000) :
    0.27 * L ^ 2 ∈ Set.Icc (406340450883 / 25 : ℝ) 24300000000 := by
  have hL₀ : (0 : ℝ) < L := (by norm_num only : (0 : ℝ) < 245354).trans_le hL.1
  have hm : (0.27 : ℝ) * 245354 ^ 2 ≤ 0.27 * L ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num only) hL.1 2) (by norm_num only)
  have hM : 0.27 * L ^ 2 ≤ (0.27 : ℝ) * 300000 ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀.le hL.2 2) (by norm_num only)
  constructor
  · norm_num only at hm ⊢
    exact hm
  · norm_num only at hM ⊢
    exact hM

/-- The new cutoff lies within the first overlap band of the staircase
comparison throughout the additional logarithmic interval. -/
public theorem finite027_log_band {L : ℝ} (hL : L ∈ Set.Icc (245354 : ℝ) 300000) :
    Real.log (0.27 * L ^ 2) ∈ Set.Icc (23.51 : ℝ) 23.914 := by
  obtain ⟨hm, hM⟩ := finite027_cutoff_band hL
  have hlo : (406340450883 / 25 : ℝ) = 0.27 * 245354 ^ 2 := by norm_num only
  have hhi : (24300000000 : ℝ) = 0.27 * 300000 ^ 2 := by norm_num only
  rw [hlo] at hm
  rw [hhi] at hM
  have hmin : (0 : ℝ) < 0.27 * 245354 ^ 2 := by norm_num only
  have hX := hmin.trans_le hm
  exact
    ⟨finite027_log_first.trans (Real.log_le_log hmin hm),
      (Real.log_le_log hX hM).trans finite027_log_final.2⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
