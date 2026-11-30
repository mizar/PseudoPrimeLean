/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Local small-index anchors for N23E -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm cap for the common index threshold. -/
private theorem index_log_le : Real.log (242 : ℝ) ≤ (548893773 / 100000000) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound (N := 242) (j := 8) (n := 16) (lo := 0) (hi :=
        (548893773 / 100000000)) (by decide +kernel)).2

/-- The local correction on the log interval `[190, 195]`. -/
private theorem anchor_1 : IndexAnchorOn 242 (23979 / 50000) (190) (195) := by
  exact
    IndexAnchorOn.of_check (b := (455601 / 5000)) (δ := (33639 / 5000)) (ε := 1 / 1000000) (k := 7)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[195, 197]`. -/
private theorem anchor_2 : IndexAnchorOn 242 (23979 / 50000) (195) 197 := by
  exact
    IndexAnchorOn.of_check (b := (935181 / 10000)) (δ := (676739 / 100000)) (ε := 1 / 1000000) (k :=
      7) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The checked local corrections cover the complete small-index band. -/
public theorem interior_n23e_anchors : IndexAnchorOn 242 (23979 / 50000) (190) 197 :=
  (anchor_1.join anchor_2 le_rfl)

end PseudoPrime.PrimeTestBounds.MillerRabin
