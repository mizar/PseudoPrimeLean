/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenNumerics

/-! # Corrections for the first seven shifted semiprime cells -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The even correction at radius 8.184 exceeds 3.28665, as checked
with a rational logarithm enclosure at scale eight. -/
public theorem local_correction_8184 :
    (328665 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (8184 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (8184 / 1000) (3286651 / 1000000) 3 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The even correction at radius 8.425 exceeds 3.33343, as checked
with a rational logarithm enclosure at scale eight. -/
public theorem local_correction_8425 :
    (333343 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (8425 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (8425 / 1000) (3333431 / 1000000) 3 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The even correction at radius 8.543 exceeds 3.35569, as checked
with a rational logarithm enclosure at scale eight. -/
public theorem local_correction_8543 :
    (335569 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (8543 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (8543 / 1000) (3355691 / 1000000) 3 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The even correction at radius 8.887 exceeds 3.41835, as checked
with a rational logarithm enclosure at scale eight. -/
public theorem local_correction_8887 :
    (341835 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (8887 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (8887 / 1000) (3418351 / 1000000) 3 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The even correction at radius 9.109 exceeds 3.45713, as checked
with a rational logarithm enclosure at scale eight. -/
public theorem local_correction_9109 :
    (345713 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (9109 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (9109 / 1000) (3457131 / 1000000) 3 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The even correction at radius 9.432 exceeds 3.51143, as checked
with a rational logarithm enclosure at scale eight. -/
public theorem local_correction_9432 :
    (351143 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (9432 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (9432 / 1000) (3511431 / 1000000) 3 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The even correction at radius 9.847 exceeds 3.57779, as checked
with a rational logarithm enclosure at scale eight. -/
public theorem local_correction_9847 :
    (357779 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (9847 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (9847 / 1000) (3577791 / 1000000) 3 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

end PseudoPrime.PrimeTestBounds.MillerRabin
