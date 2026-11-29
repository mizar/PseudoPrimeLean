/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Local small-index anchors for N22A -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm cap for the common index threshold. -/
private theorem index_log_le : Real.log (350 : ℝ) ≤ (146448329 / 25000000) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound (N := 350) (j := 9) (n := 48) (lo := 0) (hi :=
        (146448329 / 25000000)) (by decide +kernel)).2

/-- The local correction on the log interval `[55, 64.86]`. -/
private theorem anchor_1 : IndexAnchorOn 350 (5863 / 12500) 55 (3243 / 50) := by
  exact
    IndexAnchorOn.of_check (b := (64493 / 2500)) (δ := (493739 / 100000)) (ε := 1 / 1000000) (k :=
      5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[64.86, 72.09]`. -/
private theorem anchor_2 : IndexAnchorOn 350 (5863 / 12500) (3243 / 50) (7209 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (19013709 / 625000)) (δ := (25807 / 5000)) (ε := 1 / 1000000) (k :=
      5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[72.09, 75]`. -/
private theorem anchor_3 : IndexAnchorOn 350 (5863 / 12500) (7209 / 100) 75 := by
  exact
    IndexAnchorOn.of_check (b := (42266367 / 1250000)) (δ := (3316 / 625)) (ε := 1 / 1000000) (k :=
      5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The checked local corrections cover the complete small-index band. -/
public theorem interior_n22a_anchors : IndexAnchorOn 350 (5863 / 12500) 55 75 :=
  ((anchor_1).join anchor_2 le_rfl).join anchor_3 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
