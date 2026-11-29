/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShiftCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenNumerics

/-! # Shared radius-sixteen shift for the two half-log factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The local correction at radius sixteen strictly exceeds `107/25`. -/
private theorem correction_sixteen :
    (107 / 25 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection 16 := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck 16 (107 / 25 + 1 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] at h
  linarith only [h]

/-- One radius-sixteen certificate supplies both half-log factor bands.
The caller provides the scalar radius inequalities at the interval endpoints. -/
public theorem half_log_shift16 {c u v : ℚ} (hu : 0 < (u : ℝ)) (hc : 0 ≤ (c : ℝ))
    (hd : (2 : ℝ) * (107 / 25) ≤ (u : ℝ)) (hcut : (16 : ℝ) ^ 2 ≤ (c : ℝ) * (u : ℝ) ^ 2)
    (hlin : (1 / 2 - (107 / 25 : ℝ) / (v : ℝ)) ^ 2 ≤ (c : ℝ)) :
    BoundOn FourFactors c u v ∧ BoundOn ThreeNonUKT c u v :=
  ⟨BoundOn.half_log_shift_from four_half_log hu hc (by norm_num only) (by norm_num only) hd
      correction_sixteen hcut hlin,
    BoundOn.half_log_shift_from three_nonuniform_half_log hu hc (by norm_num only)
      (by norm_num only) hd correction_sixteen hcut hlin⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
