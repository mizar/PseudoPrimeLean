/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevIntegralMain194

/-! # Elementary comparison for the integrated bound with reciprocal constant 0.33 -/

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The elementary comparison for the integrated ψ estimate with reciprocal
constant 0.33. The offset absorbs the integrated residual and smoothing cost. -/
@[expose]
public noncomputable def simplePsiLog33 (L : ℝ) : ℝ :=
  integratedPsiMain L + 3667 / 10000

/-- The elementary formula for numerical evaluation uses one logarithm. -/
public theorem simplePsiLog33_eq (L : ℝ) :
    simplePsiLog33 L =
      ((L / 2 - Real.log (5 * L / 6) + 1) ^ 2 + 1 + 5 * L / 6) / (2 * Real.pi) + 67 / 200 := by
  unfold simplePsiLog33 integratedPsiMain
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The rational endpoint certificates show that the elementary comparison
at `45/2` is strictly below the Lee–Nosal target by `1/200`. -/
private theorem simple33_gap_endpoint :
    simplePsiLog33 (45 / 2) < leeNosalPsiLog (45 / 2) - 1 / 200 := by
  have hL :=
    Analysis.rationalLogIntervalCheck_sound (N := 45 / 2) (j := 4) (n := 16) (lo := 311 / 100)
      (hi := 78 / 25) (by decide +kernel)
  have hk :=
    Analysis.rationalLogIntervalCheck_sound (N := 6 / 5) (j := 0) (n := 8) (lo := 0) (hi :=
      19 / 100) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hL hk
  have hlog : Real.log (5 * (45 / 2 : ℝ) / 6) = Real.log (45 / 2 : ℝ) - Real.log (6 / 5 : ℝ) := by
    rw [show 5 * (45 / 2 : ℝ) / 6 = (45 / 2) / (6 / 5) by norm_num only,
      Real.log_div (by norm_num only) (by norm_num only)]
  have ha : 0 ≤ (45 / 2 : ℝ) / 2 - Real.log (5 * (45 / 2 : ℝ) / 6) := by
    rw [hlog]
    linarith only [hL.2, hk.1]
  have hb : (45 / 2 : ℝ) / 2 - Real.log (5 * (45 / 2 : ℝ) / 6) ≤ 833 / 100 := by
    rw [hlog]
    linarith only [hL.1, hk.2]
  have hsq := pow_le_pow_left₀ (add_nonneg ha zero_le_one) (add_le_add hb (le_refl (1 : ℝ))) 2
  rw [hlog] at hsq
  have hgap : (3717 / 10000 : ℝ) < leeNosalPsiLog (45 / 2) - integratedPsiMain (45 / 2) := by
    rw [integrated_main_gap_eq (by norm_num only : (0 : ℝ) < 45 / 2)]
    apply (lt_div_iff₀ (mul_pos (by norm_num only : (0 : ℝ) < 8) Real.pi_pos)).2
    nlinarith only [hsq, hL.2, Real.pi_lt_d4]
  unfold simplePsiLog33
  linarith only [hgap]

/-- The endpoint margin persists for every logarithmic argument at least
`45/2`, by the existing monotonicity of the integrated main-term gap. -/
public theorem simplePsiLog33_lt_target {L : ℝ} (hL : (45 / 2 : ℝ) ≤ L) :
    simplePsiLog33 L < leeNosalPsiLog L - 1 / 200 := by
  have h :=
    integratedPsiMain_gap_mono.monotoneOn
      (show (45 / 2 : ℝ) ∈ Set.Ici (97 / 5 : ℝ) by norm_num only [Set.mem_Ici])
      (show L ∈ Set.Ici (97 / 5 : ℝ) from (by norm_num only : (97 / 5 : ℝ) ≤ 45 / 2).trans hL) hL
  have h₀ := simple33_gap_endpoint
  unfold simplePsiLog33 at h₀ ⊢
  linarith only [h, h₀]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
