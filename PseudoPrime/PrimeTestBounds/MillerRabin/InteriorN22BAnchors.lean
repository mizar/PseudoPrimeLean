/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Local small-index anchors for N22B -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm cap for the common index threshold. -/
private theorem index_log_le : Real.log (280 : ℝ) ≤ (563478961 / 100000000) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound (N := 280) (j := 8) (n := 48) (lo := 0) (hi :=
        (563478961 / 100000000)) (by decide +kernel)).2

/-- The local correction on the log interval `[75, 82.1]`. -/
private theorem anchor_1 : IndexAnchorOn 280 (5863 / 12500) 75 (821 / 10) := by
  exact
    IndexAnchorOn.of_check (b := (17589 / 500)) (δ := (26799 / 5000)) (ε := 1 / 1000000) (k := 5)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[82.1, 86.12]`. -/
private theorem anchor_2 : IndexAnchorOn 280 (5863 / 12500) (821 / 10) (2153 / 25) := by
  exact
    IndexAnchorOn.of_check (b := (4813523 / 125000)) (δ := (548419 / 100000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[86.12, 88.26]`. -/
private theorem anchor_3 : IndexAnchorOn 280 (5863 / 12500) (2153 / 25) (4413 / 50) := by
  exact
    IndexAnchorOn.of_check (b := (12623039 / 312500)) (δ := (555027 / 100000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[88.26, 89.36]`. -/
private theorem anchor_4 : IndexAnchorOn 280 (5863 / 12500) (4413 / 50) (2234 / 25) := by
  exact
    IndexAnchorOn.of_check (b := (25873419 / 625000)) (δ := (55843 / 10000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[89.36, 89.91]`. -/
private theorem anchor_5 : IndexAnchorOn 280 (5863 / 12500) (2234 / 25) (8991 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (6548971 / 156250)) (δ := (11203 / 2000)) (ε := 1 / 1000000) (k :=
      5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[89.91, 90]`. -/
private theorem anchor_6 : IndexAnchorOn 280 (5863 / 12500) (8991 / 100) 90 := by
  exact
    IndexAnchorOn.of_check (b := (52714233 / 1250000)) (δ := (561003 / 100000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The checked local corrections cover the complete small-index band. -/
public theorem interior_n22b_anchors : IndexAnchorOn 280 (5863 / 12500) 75 90 :=
  (((anchor_1.join anchor_2 le_rfl).join anchor_3 le_rfl).join anchor_4 le_rfl).join
    (anchor_5.join anchor_6 le_rfl) le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
