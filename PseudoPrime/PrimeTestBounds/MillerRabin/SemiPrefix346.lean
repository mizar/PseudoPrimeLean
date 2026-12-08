/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix306
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftedCell449
import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenNumerics
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound8
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound9

/-! # Shifted semiprime cells at coefficient 0.20 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked local correction supplies the shift for SP18. -/
private theorem correction_181 :
    (407702 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (13819 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (13819 / 1000) (4077021 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP18 semiprime cell uses the count through 181 and the certified local shift. -/
private theorem cell_181 : BoundOn SemiFactors (20 / 100) (306 / 10) (3239 / 100) := by
  exact
    BoundOn.semi449_cell (B := 181) (next := 191) (H := 172) (C := 997591) (j := 21) (D :=
      145062 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_181_172 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_181
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP19. -/
private theorem correction_199 :
    (41476 / 10000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (14524 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (14524 / 1000) (4147601 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP19 semiprime cell uses the count through 199 and the certified local shift. -/
private theorem cell_199 : BoundOn SemiFactors (20 / 100) (3239 / 100) (3372 / 100) := by
  exact
    BoundOn.semi449_cell (B := 199) (next := 211) (H := 179) (C := 1738522) (j := 22) (D :=
      150616 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_199_179 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_199
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP20. -/
private theorem correction_227 :
    (420529 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (15131 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (15131 / 1000) (4205291 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP20 semiprime cell uses the count through 227 and the certified local shift. -/
private theorem cell_227 : BoundOn SemiFactors (20 / 100) (3372 / 100) (346 / 10) := by
  exact
    BoundOn.semi449_cell (B := 227) (next := 229) (H := 186) (C := 2904198) (j := 23) (D :=
      155748 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_227_186 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_227
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The closed semiprime prefix at coefficient 0.20 includes the previous
prefix and the next 3 certified shifted cells. -/
public theorem semi_bound_eight_to_346 : BoundOn SemiFactors (20 / 100) 8 (346 / 10) := by
  have h0 := semi_bound_eight_to_306.weaken (show (_ : ℚ) ≤ 20 / 100 by norm_num only)
  have h1 := h0.join cell_181 (by norm_num only)
  have h2 := h1.join cell_199 (le_rfl)
  exact h2.join cell_227 (le_rfl)

end PseudoPrime.PrimeTestBounds.MillerRabin
