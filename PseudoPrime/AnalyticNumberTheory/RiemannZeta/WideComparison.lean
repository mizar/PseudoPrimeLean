/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleWindow
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleTangent
import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevSqrt81Million

/-! # Finite range and logarithmic tangents for the 6.598 estimate -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- From 101 to one million, the tangent to log at 4 places the
6.598 bound above the unconditional normalized error certificate. -/
theorem psi_6598_million {x : ℝ} (hx : 101 ≤ x) (hu : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincLogBound 6.598 (Real.log x) := by
  have ha :=
    Analysis.rationalLogIntervalCheck_sound (N := 101) (j := 7) (n := 16) (lo := 9 / 2) (hi := 5)
      (by decide +kernel)
  have hb :=
    Analysis.rationalLogIntervalCheck_sound (N := 4) (j := 2) (n := 16) (lo := 1) (hi := 7 / 5)
      (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_one] at ha hb
  have hl : 9 / 2 ≤ Real.log x := ha.1.trans (Real.log_le_log (by norm_num only) hx)
  have hp : 0 < Real.log x := by linarith only [hl]
  have ht := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num only : (0 : ℝ) < 4))
  rw [Real.log_div hp.ne' (by norm_num only)] at ht
  have hd : 4.99 ≤ Real.log x - 4 * Real.log (Real.log x) + 6.598 := by linarith only [hb.2, ht]
  apply (Arithmetic.psi81_million (by linarith only [hx] : 17 ≤ x) hu).trans
  unfold sincLogBound
  apply (le_div_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
  linarith only [mul_le_mul hl hd (by norm_num only) hp.le, Real.pi_lt_d2]

/-- The trial width 0.9644 L and the tangent at 280 give a scaled
gap at most 64 for the intermediate logarithmic range. -/
private theorem gap_at_280 {L t : ℝ} (hl : 13 ≤ L) (ht : 10 ≤ t)
    (hs : t + 2 * Real.log (3 * t) = L + 3.423658) :
    t ^ 2 + 4 * t + 4 * 1.114441474759 - L * (L - 4 * Real.log L + 6.598) ≤ 64 := by
  have hw :=
    Analysis.rationalLogIntervalCheck_sound (N := 28932 / 10000) (j := 2) (n := 24) (lo :=
      1062363 / 1000000) (hi := 2) (by decide +kernel)
  have ha :=
    Analysis.rationalLogIntervalCheck_sound (N := 280) (j := 9) (n := 24) (lo := 1) (hi :=
      5634790 / 1000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_one] at hw ha
  have hc : 1.711829 - Real.log (3 * 0.9644) ≤ 0.64947 := by
    rw [show (3 : ℝ) * 0.9644 = 28932 / 10000 by norm_num only]
    linarith only [hw.1]
  have h :=
    gap_majorant hl ht hs (by norm_num only) hc (by norm_num only)
      (by norm_num only : (13 : ℝ) ≤ 280)
      (show Real.log 280 - 0.64947 ≤ 4.98533 by linarith only [ha.2])
  linarith only [hl, h]

/-- The trial width 0.9892 L and the tangent at 1200 give a scaled
gap at most -2 for the upper logarithmic range. -/
private theorem gap_at_1200 {L t : ℝ} (hl : 1200 ≤ L) (ht : 10 ≤ t)
    (hs : t + 2 * Real.log (3 * t) = L + 3.423658) :
    t ^ 2 + 4 * t + 4 * 1.114441474759 - L * (L - 4 * Real.log L + 6.598) ≤ -2 := by
  have hw :=
    Analysis.rationalLogIntervalCheck_sound (N := 29676 / 10000) (j := 2) (n := 24) (lo :=
      1087753 / 1000000) (hi := 2) (by decide +kernel)
  have ha :=
    Analysis.rationalLogIntervalCheck_sound (N := 1200) (j := 11) (n := 24) (lo := 1) (hi :=
      7090077 / 1000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_one] at hw ha
  have hc : 1.711829 - Real.log (3 * 0.9892) ≤ 0.62408 := by
    rw [show (3 : ℝ) * 0.9892 = 29676 / 10000 by norm_num only]
    linarith only [hw.1]
  have h :=
    gap_majorant (by linarith only [hl]) ht hs (by norm_num only) hc (by norm_num only)
      (by norm_num only : (13 : ℝ) ≤ 1200)
      (show Real.log 1200 - 0.62408 ≤ 6.46601 by linarith only [ha.2])
  linarith only [hl, h]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
