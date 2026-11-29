/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix245
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftedCell449
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftCorrections17
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound5
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound6

/-! # Semiprime coverage using the shared scale-ten table -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Cell SP08 uses the shared scale-ten table and its certified local shift. -/
private theorem cell_101 : BoundOn SemiFactors (17 / 100) (49 / 2) (251 / 10) := by
  exact
    BoundOn.semi449_cell (B := 101) (next := 103) (H := 130) (C := 42082) (j := 17) (D :=
      (22681 / 2000)) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_101_130 (by decide +kernel) (by decide +kernel) (by norm_num only)
      local_correction_10147 (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- Cell SP09 uses the shared scale-ten table and its certified local shift. -/
private theorem cell_107 : BoundOn SemiFactors (17 / 100) (251 / 10) (644 / 25) := by
  exact
    BoundOn.semi449_cell (B := 107) (next := 109) (H := 134) (C := 58704) (j := 17) (D :=
      (58367 / 5000)) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_107_134 (by decide +kernel) (by decide +kernel) (by norm_num only)
      local_correction_10439 (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- Cell SP10 uses the shared scale-ten table and its certified local shift. -/
private theorem cell_109 : BoundOn SemiFactors (17 / 100) (644 / 25) (523 / 20) := by
  exact
    BoundOn.semi449_cell (B := 109) (next := 113) (H := 136) (C := 69376) (j := 18) (D :=
      (29601 / 2500)) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_109_136 (by decide +kernel) (by decide +kernel) (by norm_num only)
      local_correction_10629 (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- Cell SP11 uses the shared scale-ten table and its certified local shift. -/
private theorem cell_113 : BoundOn SemiFactors (17 / 100) (523 / 20) (1367 / 50) := by
  exact
    BoundOn.semi449_cell (B := 113) (next := 127) (H := 143) (C := 110778) (j := 18) (D :=
      (30771 / 2500)) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_113_143 (by decide +kernel) (by decide +kernel) (by norm_num only)
      local_correction_11268 (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- Cell SP12 uses the shared scale-ten table and its certified local shift. -/
private theorem cell_127 : BoundOn SemiFactors (17 / 100) (1367 / 50) (137 / 5) := by
  exact
    BoundOn.semi449_cell (B := 127) (next := 131) (H := 145) (C := 130217) (j := 18) (D :=
      (124701 / 10000)) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_127_145 (by decide +kernel) (by decide +kernel) (by norm_num only)
      local_correction_11444 (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- Join the certified shifted cells to the preceding semiprime prefix. -/
public theorem semi_bound_eight_to_274 : BoundOn SemiFactors (17 / 100) 8 (137 / 5) := by
  have h0 := (semi_bound_eight_to_245.weaken (by norm_num only)).join cell_101 (by norm_num only)
  have h1 := h0.join cell_107 le_rfl
  have h2 := h1.join cell_109 le_rfl
  have h3 := h2.join cell_113 le_rfl
  exact h3.join cell_127 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
