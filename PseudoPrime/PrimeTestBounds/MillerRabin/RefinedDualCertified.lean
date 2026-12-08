/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualData
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualCellCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualRoots000
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualRoots003
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualRoots015
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualRoots043
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualRoots073
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFourierDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The unconditional Appendix B Fourier certificate -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem refined_dual_all_roots (i : Fin 105) : refinedDualRootCheck i = true := by
  by_cases h3 : i.val < 3
  · exact refined_dual_roots_000 i (Nat.zero_le _) h3
  by_cases h15 : i.val < 15
  · exact refined_dual_roots_003 i (Nat.le_of_not_gt h3) h15
  by_cases h43 : i.val < 43
  · exact refined_dual_roots_015 i (Nat.le_of_not_gt h15) h43
  by_cases h73 : i.val < 73
  · exact refined_dual_roots_043 i (Nat.le_of_not_gt h43) h73
  exact refined_dual_roots_073 i (Nat.le_of_not_gt h73) i.isLt

/-- The certified stepped weight in the original Fourier variable. Its
levels are the Appendix B jumps integrated against the exponential ramp. -/
noncomputable def refinedDualFourierWeight (t : ℝ) : ℂ :=
  steppedDualWeight 241 refinedDualJump (3 / 100) (Real.pi * t)

/-- The Appendix B weight has a uniform EP2 Fourier bound strictly
below the claimed cap, in the original `2π` normalization. -/
theorem refined_dual_certified_transform :
    ∃ B : ℝ,
      0 ≤ B ∧
        B < 320717 / 250000 ∧
        ∀ x : ℝ, 2 * Real.pi * ‖FourierTransform.fourier refinedDualFourierWeight x‖ ≤ B := by
  have hδ : (0 : ℝ) < 1 / 4000000 := by norm_num only
  have hBand :=
    refined_dual_band_of_dyadic (δ := (1 / 4000000 : ℝ)) refinedDualForest fun i _ hp ↦
      refined_dual_root_check_sound (refined_dual_all_roots i) hp
  obtain ⟨B, hB, hC, hb⟩ :=
    stepped_dual_integral_cap (by norm_num only : (0 : ℝ) < 3 / 100)
      (by norm_num only : (0 : ℝ) < 320717 / 250000) hδ hBand
  refine ⟨B, hB, hC, fun x ↦ ?_⟩
  let f (t : ℝ) :=
    steppedDualWeight 241 refinedDualJump (3 / 100) t *
      Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I)
  have hs (t : ℝ) :
    refinedDualFourierWeight t * Complex.exp (-((2 * t * (Real.pi * x) : ℝ) : ℂ) * Complex.I) =
      f (Real.pi * t) := by
    rw [show 2 * t * (Real.pi * x) = 2 * x * (Real.pi * t) by ring]
    rfl
  rw [dual_fourier_eq]
  simp_rw [hs]
  rw [MeasureTheory.Measure.integral_comp_mul_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (abs_nonneg _), abs_of_pos (inv_pos.mpr Real.pi_pos), mul_assoc, ←
    mul_assoc Real.pi, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  exact hb x

/-- Appendix B gives a positive common Fourier bound strictly below
`320717 / 250000` and the corresponding strict comparison for the
three-index average method. All 105 unit intervals used for the bound
have been checked. -/
theorem refined_dual_certified_bound :
    ∃ B : ℝ,
      0 < B ∧
        B < 320717 / 250000 ∧
        (0.27005581768975627061 : ℝ) < 4 / (9 * B ^ 2) ∧
        ∀ {F : ℝ → ℂ},
          MeasureTheory.Integrable F →
            (∀ t : ℝ, (FourierTransform.fourier F t).im = 0) →
            MeasureTheory.Integrable (refinedFourierObjective F) →
            2 * Real.pi * (∫ t : ℝ, refinedFourierObjective F t) ≤ B * ∫ x : ℝ, ‖F x‖ := by
  obtain ⟨B, hB, hC, hb⟩ := refined_dual_fourier_of_roots refined_dual_all_roots
  let B' := (B + 320717 / 250000) / 2
  have hpos : 0 < B' := by
    dsimp only [B']
    linarith only [hB, show (0 : ℝ) < 320717 / 250000 by norm_num only]
  have hlt : B' < 320717 / 250000 := by
    dsimp only [B']; linarith only [hC]
  have hle : B ≤ B' := by
    dsimp only [B']; linarith only [hC]
  refine ⟨B', hpos, hlt, refined_dual_method_threshold hpos hlt, ?_⟩
  intro F hF him hInt
  exact
    (hb hF him hInt).trans
      (mul_le_mul_of_nonneg_right hle (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _))

end PseudoPrime.PrimeTestBounds.MillerRabin
