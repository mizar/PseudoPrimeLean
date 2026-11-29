/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Local small-index anchors for N215 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm cap for the common index threshold. -/
private theorem index_log_le : Real.log (245 : ℝ) ≤ (550125822 / 100000000) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound (N := 245) (j := 8) (n := 48) (lo := 0) (hi :=
        (550125822 / 100000000)) (by decide +kernel)).2

/-- The local correction on the log interval `[55, 59.76]`. -/
private theorem anchor_1 : IndexAnchorOn 245 (1449 / 3125) 55 (1494 / 25) := by
  exact
    IndexAnchorOn.of_check (b := (15939 / 625)) (δ := (492179 / 100000)) (ε := 1 / 1000000) (k := 5)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[59.76, 62.87]`. -/
private theorem anchor_2 : IndexAnchorOn 245 (1449 / 3125) (1494 / 25) (6287 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (2164806 / 78125)) (δ := (100689 / 20000)) (ε := 1 / 1000000) (k :=
      5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[62.87, 64.76]`. -/
private theorem anchor_3 : IndexAnchorOn 245 (1449 / 3125) (6287 / 100) (1619 / 25) := by
  exact
    IndexAnchorOn.of_check (b := (9109863 / 312500)) (δ := (255169 / 50000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[64.76, 65]`. -/
private theorem anchor_4 : IndexAnchorOn 245 (1449 / 3125) (1619 / 25) 65 := by
  exact
    IndexAnchorOn.of_check (b := (2345931 / 78125)) (δ := (257183 / 50000)) (ε := 1 / 1000000) (k :=
      5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The checked local corrections cover the complete small-index band. -/
public theorem interior_n215_anchors : IndexAnchorOn 245 (1449 / 3125) 55 65 :=
  ((anchor_1.join anchor_2 le_rfl).join anchor_3 le_rfl).join anchor_4 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
