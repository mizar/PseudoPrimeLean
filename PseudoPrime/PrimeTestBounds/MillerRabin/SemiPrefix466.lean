/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix346
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftedCell449
import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenNumerics
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound10
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound11
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound12
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound13
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound14
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound15
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound16
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound17

/-! # Shifted semiprime cells at coefficient 0.21 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked local correction supplies the shift for SP21. -/
private theorem correction_251 :
    (428606 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (1603 / 100) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (1603 / 100) (4286061 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP21 semiprime cell uses the count through 251 and the certified local shift. -/
private theorem cell_251 : BoundOn SemiFactors (21 / 100) (346 / 10) (3663 / 100) := by
  exact
    BoundOn.semi449_cell (B := 251) (next := 257) (H := 196) (C := 6152768) (j := 24) (D :=
      163255 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_251_196 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_251
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP22. -/
private theorem correction_281 :
    (435303 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (16821 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (16821 / 1000) (4353031 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP22 semiprime cell uses the count through 281 and the certified local shift. -/
private theorem cell_281 : BoundOn SemiFactors (21 / 100) (3663 / 100) (3813 / 100) := by
  exact
    BoundOn.semi449_cell (B := 281) (next := 283) (H := 204) (C := 11738474) (j := 25) (D :=
      169715 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_281_204 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_281
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP23. -/
private theorem correction_293 :
    (440938 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (1752 / 100) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (1752 / 100) (4409381 / 1000000) 5 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP23 semiprime cell uses the count through 293 and the certified local shift. -/
private theorem cell_293 : BoundOn SemiFactors (21 / 100) (3813 / 100) (3942 / 100) := by
  exact
    BoundOn.semi449_cell (B := 293) (next := 307) (H := 212) (C := 20086085) (j := 26) (D :=
      175086 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_293_212 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_293
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP24. -/
private theorem correction_317 :
    (446127 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (18192 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (18192 / 1000) (4461271 / 1000000) 5 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP24 semiprime cell uses the count through 317 and the certified local shift. -/
private theorem cell_317 : BoundOn SemiFactors (21 / 100) (3942 / 100) (4067 / 100) := by
  exact
    BoundOn.semi449_cell (B := 317) (next := 331) (H := 219) (C := 33879718) (j := 27) (D :=
      180314 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_317_219 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_317
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP25. -/
private theorem correction_347 :
    (449766 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (1868 / 100) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (1868 / 100) (4497661 / 1000000) 5 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP25 semiprime cell uses the count through 347 and the certified local shift. -/
private theorem cell_347 : BoundOn SemiFactors (21 / 100) (4067 / 100) (4157 / 100) := by
  exact
    BoundOn.semi449_cell (B := 347) (next := 349) (H := 224) (C := 49176451) (j := 27) (D :=
      18404 / 1000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_347_224 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_347
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP26. -/
private theorem correction_359 :
    (453218 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (19156 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (19156 / 1000) (4532181 / 1000000) 5 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP26 semiprime cell uses the count through 359 and the certified local shift. -/
private theorem cell_359 : BoundOn SemiFactors (21 / 100) (4157 / 100) (4245 / 100) := by
  exact
    BoundOn.semi449_cell (B := 359) (next := 367) (H := 229) (C := 71411812) (j := 28) (D :=
      187771 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_359_229 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_359
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP27. -/
private theorem correction_373 :
    (455417 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (19466 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (19466 / 1000) (4554171 / 1000000) 5 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP27 semiprime cell uses the count through 373 and the certified local shift. -/
private theorem cell_373 : BoundOn SemiFactors (21 / 100) (4245 / 100) (4307 / 100) := by
  exact
    BoundOn.semi449_cell (B := 373) (next := 379) (H := 233) (C := 95055080) (j := 28) (D :=
      190631 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_373_233 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_373
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP28. -/
private theorem correction_389 :
    (458592 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (19923 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (19923 / 1000) (4585921 / 1000000) 5 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP28 semiprime cell uses the count through 389 and the certified local shift. -/
private theorem cell_389 : BoundOn SemiFactors (21 / 100) (4307 / 100) (4393 / 100) := by
  exact
    BoundOn.semi449_cell (B := 389) (next := 397) (H := 238) (C := 137485943) (j := 29) (D :=
      194321 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_389_238 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_389
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP29. -/
private theorem correction_401 :
    (460628 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (20222 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (20222 / 1000) (4606281 / 1000000) 5 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP29 semiprime cell uses the count through 401 and the certified local shift. -/
private theorem cell_401 : BoundOn SemiFactors (21 / 100) (4393 / 100) (4447 / 100) := by
  exact
    BoundOn.semi449_cell (B := 401) (next := 409) (H := 241) (C := 172381017) (j := 29) (D :=
      196583 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_401_241 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_401
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP30. -/
private theorem correction_409 :
    (462279 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (20468 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (20468 / 1000) (4622791 / 1000000) 5 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP30 semiprime cell uses the count through 409 and the certified local shift. -/
private theorem cell_409 : BoundOn SemiFactors (21 / 100) (4447 / 100) (4488 / 100) := by
  exact
    BoundOn.semi449_cell (B := 409) (next := 419) (H := 243) (C := 198643690) (j := 29) (D :=
      198001 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_409_243 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_409
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP31. -/
private theorem correction_421 :
    (464205 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (20759 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (20759 / 1000) (4642051 / 1000000) 5 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP31 semiprime cell uses the count through 421 and the certified local shift. -/
private theorem cell_421 : BoundOn SemiFactors (21 / 100) (4488 / 100) (4547 / 100) := by
  exact
    BoundOn.semi449_cell (B := 421) (next := 431) (H := 247) (C := 263800797) (j := 29) (D :=
      200838 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_421_247 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_421
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP32. -/
private theorem correction_433 :
    (465461 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (20951 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (20951 / 1000) (4654611 / 1000000) 5 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP32 semiprime cell uses the count through 433 and the certified local shift. -/
private theorem cell_433 : BoundOn SemiFactors (21 / 100) (4547 / 100) (4584 / 100) := by
  exact
    BoundOn.semi449_cell (B := 433) (next := 439) (H := 249) (C := 310643193) (j := 30) (D :=
      202473 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_433_249 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_433
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP33. -/
private theorem correction_439 :
    (466077 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (21046 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (21046 / 1000) (4660771 / 1000000) 5 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP33 semiprime cell uses the count through 439 and the certified local shift. -/
private theorem cell_439 : BoundOn SemiFactors (21 / 100) (4584 / 100) (4602 / 100) := by
  exact
    BoundOn.semi449_cell (B := 439) (next := 443) (H := 250) (C := 337101785) (j := 30) (D :=
      20329 / 1000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_439_250 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_439
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP34. -/
private theorem correction_443 :
    (466994 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (21188 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (21188 / 1000) (4669941 / 1000000) 5 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP34 semiprime cell uses the count through 443 and the certified local shift. -/
private theorem cell_443 : BoundOn SemiFactors (21 / 100) (4602 / 100) (4625 / 100) := by
  exact
    BoundOn.semi449_cell (B := 443) (next := 449) (H := 251) (C := 365818346) (j := 30) (D :=
      204107 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_443_251 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_443
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP35. -/
private theorem correction_449 :
    (468197 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (21376 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (21376 / 1000) (4681971 / 1000000) 5 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP35 semiprime cell uses the count through 449 and the certified local shift. -/
private theorem cell_449 : BoundOn SemiFactors (21 / 100) (4625 / 100) (466 / 10) := by
  exact
    BoundOn.semi449_cell (B := 449) (next := 457) (H := 253) (C := 421092599) (j := 30) (D :=
      205515 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_449_253 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_449
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The closed semiprime prefix at coefficient 0.21 includes the previous
prefix and the next 15 certified shifted cells. -/
public theorem semi_bound_eight_to_466 : BoundOn SemiFactors (21 / 100) 8 (466 / 10) := by
  have h0 := semi_bound_eight_to_346.weaken (show (_ : ℚ) ≤ 21 / 100 by norm_num only)
  have h1 := h0.join cell_251 (by norm_num only)
  have h2 := h1.join cell_281 (le_rfl)
  have h3 := h2.join cell_293 (le_rfl)
  have h4 := h3.join cell_317 (le_rfl)
  have h5 := h4.join cell_347 (le_rfl)
  have h6 := h5.join cell_359 (le_rfl)
  have h7 := h6.join cell_373 (le_rfl)
  have h8 := h7.join cell_389 (le_rfl)
  have h9 := h8.join cell_401 (le_rfl)
  have h10 := h9.join cell_409 (le_rfl)
  have h11 := h10.join cell_421 (le_rfl)
  have h12 := h11.join cell_433 (le_rfl)
  have h13 := h12.join cell_439 (le_rfl)
  have h14 := h13.join cell_443 (le_rfl)
  exact h14.join cell_449 (le_rfl)

end PseudoPrime.PrimeTestBounds.MillerRabin
