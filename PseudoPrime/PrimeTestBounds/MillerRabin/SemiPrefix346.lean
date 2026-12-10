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

/-! # Shifted semiprime cells through logarithm 34.6 -/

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
private theorem cell_181 {c : ℚ} (hc : 0 ≤ c)
    (hB : (181 : ℝ) ≤ (c : ℝ) * ((306 / 10 : ℚ) : ℝ) ^ 2) :
    BoundOn SemiFactors c (306 / 10) (3239 / 100) := by
  exact
    BoundOn.semi449_cell (B := 181) (next := 191) (H := 172) (C := 997591) (j := 21) (D :=
      145062 / 10000) (by norm_num only) hc (by simpa only [Nat.cast_ofNat] using hB)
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
private theorem cell_199 {c : ℚ} (hc : 0 ≤ c)
    (hB : (199 : ℝ) ≤ (c : ℝ) * ((3239 / 100 : ℚ) : ℝ) ^ 2) :
    BoundOn SemiFactors c (3239 / 100) (3372 / 100) := by
  exact
    BoundOn.semi449_cell (B := 199) (next := 211) (H := 179) (C := 1738522) (j := 22) (D :=
      150616 / 10000) (by norm_num only) hc (by simpa only [Nat.cast_ofNat] using hB)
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
private theorem cell_227 {c a : ℚ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hB : (227 : ℝ) ≤ (c : ℝ) * (a : ℝ) ^ 2) : BoundOn SemiFactors c a (346 / 10) := by
  exact
    BoundOn.semi449_cell (B := 227) (next := 229) (H := 186) (C := 2904198) (j := 23) (D :=
      155748 / 10000) ha hc (by simpa only [Nat.cast_ofNat] using hB)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_227_186 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_227
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- The closed semiprime prefix at coefficient 0.20 includes the previous
prefix and the next 3 certified shifted cells. -/
public theorem semi_bound_eight_to_346 : BoundOn SemiFactors (20 / 100) 8 (346 / 10) := by
  have h0 := semi_bound_eight_to_306.weaken (show (_ : ℚ) ≤ 20 / 100 by norm_num only)
  have h1 :=
    h0.join (cell_181 (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]))
      (by norm_num only)
  have h2 :=
    h1.join (cell_199 (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])) le_rfl
  exact
    h2.join
      (cell_227 (a := 3372 / 100) (by norm_num only) (by norm_num only)
        (by norm_num only [Rat.cast_div, Rat.cast_ofNat]))
      le_rfl

/-- The scale-ten family through prime 211 has 2426991 products at budget 184. -/
private theorem semi211_card_184 :
    (weightedPrimeFamily (semiLabels449 211).toFinset semiWeight449 184).card = 2426991 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 184 (semiLabels449 211)
      [54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46,
        45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11,
        7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound211 184 (by decide)).symm.trans (by decide +kernel)

/-- The checked local correction shifts the semiprime cutoff up to radius 14.933. -/
private theorem correction_211 :
    (41867 / 10000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (14933 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (14933 / 1000) (418671 / 100000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- Cutoff 211 covers logarithms from 33.72 to 34.5 at coefficient 0.195. -/
private theorem cell_211 : BoundOn SemiFactors (39 / 200) (843 / 25) (69 / 2) := by
  exact
    BoundOn.semi449_cell (B := 211) (next := 223) (H := 184) (C := 2426991) (j := 23) (D := 15.3952)
      (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific])
      (by linarith only [Real.log_two_lt_d9]) semi211_card_184 (by decide +kernel)
      (by decide +kernel) (by norm_num only) correction_211 (by norm_num only [Nat.cast_ofNat])
      (by decide +kernel)

/-- Under GRH coefficient 0.195 covers semiprimes on the closed interval from 30.6 to 34.6.
The cutoff 211 extends the cutoff-199 cell far enough for the cutoff 227. -/
public theorem semi_bound_195_306_to_346 :
    BoundOn SemiFactors (39 / 200) (306 / 10) (346 / 10) := by
  have h181 :=
    cell_181 (c := 39 / 200) (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  have h199 :=
    cell_199 (c := 39 / 200) (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  have h227 :=
    cell_227 (c := 39 / 200) (a := 69 / 2) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact ((h181.join h199 le_rfl).join cell_211 (by norm_num only)).join h227 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
