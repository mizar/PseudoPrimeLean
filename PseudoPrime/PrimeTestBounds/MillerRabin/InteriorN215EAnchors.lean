/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Local small-index anchors for N215E -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm cap for the shared index threshold. -/
private theorem index_log_le : Real.log (220 : ℝ) ≤ 53937 / 10000 := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound (N := 220) (j := 8) (n := 16) (lo := 0) (hi :=
        53937 / 10000) (by decide +kernel)).2

/-- The local correction on the log interval [65, 67.5]. -/
private theorem anchor_1 : IndexAnchorOn 220 (1449 / 3125) (65) (135 / 2) := by
  exact
    IndexAnchorOn.of_check (b := 18837 / 625) (δ := 514869 / 100000) (ε := 1 / 1000000) (k := 5)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval [67.5, 68.92]. -/
private theorem anchor_2 : IndexAnchorOn 220 (1449 / 3125) (135 / 2) (1723 / 25) := by
  exact
    IndexAnchorOn.of_check (b := 39123 / 1250) (δ := 520009 / 100000) (ε := 1 / 1000000) (k := 5)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval [68.92, 69.7]. -/
private theorem anchor_3 : IndexAnchorOn 220 (1449 / 3125) (1723 / 25) (697 / 10) := by
  exact
    IndexAnchorOn.of_check (b := 2496627 / 78125) (δ := 522847 / 100000) (ε := 1 / 1000000) (k := 5)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval [69.7, 70]. -/
private theorem anchor_4 : IndexAnchorOn 220 (1449 / 3125) (697 / 10) (70) := by
  exact
    IndexAnchorOn.of_check (b := 1009953 / 31250) (δ := 524383 / 100000) (ε := 1 / 1000000) (k := 5)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The checked local corrections cover the small-index band [65, 70]. -/
public theorem interior_n215e_anchors : IndexAnchorOn 220 (1449 / 3125) 65 70 :=
  (((anchor_1).join anchor_2 le_rfl).join anchor_3 le_rfl).join anchor_4 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
