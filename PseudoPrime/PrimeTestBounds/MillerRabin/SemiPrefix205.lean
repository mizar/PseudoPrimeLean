/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix1953
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftedCell449
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftCorrections
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound3

/-! # Semiprime coverage using the shared scale-ten table -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Cell SP01 uses the shared scale-ten table and its certified local shift. -/
public theorem semi_bound_1953_to_205 : BoundOn SemiFactors (4 / 25) (1953 / 100) (41 / 2) := by
  exact
    BoundOn.semi449_cell (B := 61) (next := 67) (H := 107) (C := 6862) (j := 14) (D :=
      (95269 / 10000)) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by linarith only [Real.log_two_lt_d9])
      semi449_card_61_107 (by decide +kernel) (by decide +kernel) (by norm_num only)
      local_correction_8184 (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- Join the certified shifted cells to the preceding semiprime prefix. -/
public theorem semi_bound_eight_to_205 : BoundOn SemiFactors (4 / 25) 8 (41 / 2) := by
  exact semi_bound_eight_to_1953.join semi_bound_1953_to_205 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
