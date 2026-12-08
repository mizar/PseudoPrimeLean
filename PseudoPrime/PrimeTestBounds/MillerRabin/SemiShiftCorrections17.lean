/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenNumerics

/-! # Local corrections for the shifted coefficient 0.17 cells -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified even correction at radius 10.147 exceeds 3.62359. -/
public theorem local_correction_10147 :
    (362359 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (10147 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (10147 / 1000) (3623591 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The certified even correction at radius 10.439 exceeds 3.66656. -/
public theorem local_correction_10439 :
    (366656 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (10439 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (10439 / 1000) (3666561 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The certified even correction at radius 10.629 exceeds 3.69372. -/
public theorem local_correction_10629 :
    (369372 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (10629 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (10629 / 1000) (3693721 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The certified even correction at radius 11.268 exceeds 3.78083. -/
public theorem local_correction_11268 :
    (378083 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (11268 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (11268 / 1000) (3780831 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The certified even correction at radius 11.444 exceeds 3.80376. -/
public theorem local_correction_11444 :
    (380376 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (11444 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (11444 / 1000) (3803761 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

end PseudoPrime.PrimeTestBounds.MillerRabin
