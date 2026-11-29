/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix205
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftedCell449
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftCorrections
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound3
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound4

/-! # Semiprime coverage using the shared scale-ten table -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Cell SP02 uses the shared scale-ten table and its certified local shift. -/
private theorem cell_67 : BoundOn SemiFactors (4 / 25) (41 / 2) (43 / 2) := by
  exact
    BoundOn.semi449_cell (B := 67) (next := 71) (H := 110) (C := 8705) (j := 15) (D := (6103 / 625))
      (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_67_110 (by decide +kernel) (by decide +kernel) (by norm_num only)
      local_correction_8425 (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- Cell SP03 uses the shared scale-ten table and its certified local shift. -/
private theorem cell_71 : BoundOn SemiFactors (4 / 25) (43 / 2) (546 / 25) := by
  exact
    BoundOn.semi449_cell (B := 71) (next := 73) (H := 112) (C := 10397) (j := 15) (D :=
      (6214 / 625)) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_71_112 (by decide +kernel) (by decide +kernel) (by norm_num only)
      local_correction_8543 (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- Cell SP04 uses the shared scale-ten table and its certified local shift. -/
private theorem cell_73 : BoundOn SemiFactors (4 / 25) (546 / 25) (1127 / 50) := by
  exact
    BoundOn.semi449_cell (B := 73) (next := 79) (H := 116) (C := 14038) (j := 15) (D :=
      (51213 / 5000)) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_73_116 (by decide +kernel) (by decide +kernel) (by norm_num only)
      local_correction_8887 (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- Cell SP05 uses the shared scale-ten table and its certified local shift. -/
private theorem cell_79 : BoundOn SemiFactors (4 / 25) (1127 / 50) (1149 / 50) := by
  exact
    BoundOn.semi449_cell (B := 79) (next := 83) (H := 118) (C := 16725) (j := 16) (D :=
      (52089 / 5000)) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_79_118 (by decide +kernel) (by decide +kernel) (by norm_num only)
      local_correction_9109 (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- Cell SP06 uses the shared scale-ten table and its certified local shift. -/
private theorem cell_83 : BoundOn SemiFactors (4 / 25) (1149 / 50) (2359 / 100) := by
  exact
    BoundOn.semi449_cell (B := 83) (next := 89) (H := 122) (C := 22432) (j := 16) (D :=
      (107113 / 10000)) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_83_122 (by decide +kernel) (by decide +kernel) (by norm_num only)
      local_correction_9432 (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- Join the certified shifted cells to the preceding semiprime prefix. -/
public theorem semi_bound_eight_to_2359 : BoundOn SemiFactors (4 / 25) 8 (2359 / 100) := by
  have h0 := semi_bound_eight_to_205.join cell_67 (by norm_num only)
  have h1 := h0.join cell_71 le_rfl
  have h2 := h1.join cell_73 le_rfl
  have h3 := h2.join cell_79 le_rfl
  exact h3.join cell_83 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
