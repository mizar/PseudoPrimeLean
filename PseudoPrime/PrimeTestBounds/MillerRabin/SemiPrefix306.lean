/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix274
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftedCell449
import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenNumerics
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound6
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound7

/-! # Shifted semiprime cells at coefficient 0.18 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked local correction supplies the shift for SP13. -/
private theorem correction_131 :
    (383673 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (11703 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (11703 / 1000) (3836731 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP13 semiprime cell uses the count through 131 and the certified local shift. -/
private theorem cell_131 : BoundOn SemiFactors (18 / 100) (274 / 10) (2822 / 100) := by
  exact
    BoundOn.semi449_cell (B := 131) (next := 137) (H := 148) (C := 162643) (j := 19) (D :=
      126924 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_131_148 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_131
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP14. -/
private theorem correction_139 :
    (389818 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (12205 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (12205 / 1000) (3898181 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP14 semiprime cell uses the count through 139 and the certified local shift. -/
private theorem cell_139 : BoundOn SemiFactors (18 / 100) (2822 / 100) (2922 / 100) := by
  exact
    BoundOn.semi449_cell (B := 139) (next := 149) (H := 154) (C := 252465) (j := 19) (D :=
      131321 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_139_154 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_139
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP15. -/
private theorem correction_151 :
    (393614 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (12528 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (12528 / 1000) (3936141 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP15 semiprime cell uses the count through 151 and the certified local shift. -/
private theorem cell_151 : BoundOn SemiFactors (18 / 100) (2922 / 100) (2984 / 100) := by
  exact
    BoundOn.semi449_cell (B := 151) (next := 157) (H := 157) (C := 325532) (j := 20) (D :=
      133863 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_151_157 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_151
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP16. -/
private theorem correction_157 :
    (396336 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (12766 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (12766 / 1000) (3963361 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP16 semiprime cell uses the count through 157 and the certified local shift. -/
private theorem cell_157 : BoundOn SemiFactors (18 / 100) (2984 / 100) (3032 / 100) := by
  exact
    BoundOn.semi449_cell (B := 157) (next := 163) (H := 160) (C := 404850) (j := 20) (D :=
      136044 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_157_160 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_157
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The checked local correction supplies the shift for SP17. -/
private theorem correction_163 :
    (398077 / 100000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (12921 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (12921 / 1000) (3980771 / 1000000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- The SP17 semiprime cell uses the count through 163 and the certified local shift. -/
private theorem cell_163 : BoundOn SemiFactors (18 / 100) (3032 / 100) (306 / 10) := by
  exact
    BoundOn.semi449_cell (B := 163) (next := 167) (H := 162) (C := 474046) (j := 20) (D :=
      137622 / 10000) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_163_162 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_163
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The closed semiprime prefix at coefficient 0.18 includes the previous
prefix and the next 5 certified shifted cells. -/
public theorem semi_bound_eight_to_306 : BoundOn SemiFactors (18 / 100) 8 (306 / 10) := by
  have h0 := semi_bound_eight_to_274.weaken (show (_ : ℚ) ≤ 18 / 100 by norm_num only)
  have h1 := h0.join cell_131 (by norm_num only)
  have h2 := h1.join cell_139 (le_rfl)
  have h3 := h2.join cell_151 (le_rfl)
  have h4 := h3.join cell_157 (le_rfl)
  exact h4.join cell_163 (le_rfl)

end PseudoPrime.PrimeTestBounds.MillerRabin
