/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Local small-index anchors for N22E -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm cap for the shared index threshold. -/
private theorem index_log_le : Real.log (210 : ℝ) ≤ 53472 / 10000 := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound (N := 210) (j := 8) (n := 16) (lo := 0) (hi :=
        53472 / 10000) (by decide +kernel)).2

/-- The local correction on the log interval [90, 94.89]. -/
private theorem anchor_1 : IndexAnchorOn 210 (5863 / 12500) (90) (9489 / 100) := by
  exact
    IndexAnchorOn.of_check (b := 52767 / 1250) (δ := 280571 / 50000) (ε := 1 / 1000000) (k := 5)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval [94.89, 97.27]. -/
private theorem anchor_2 : IndexAnchorOn 210 (5863 / 12500) (9489 / 100) (9727 / 100) := by
  exact
    IndexAnchorOn.of_check (b := 55634007 / 1250000) (δ := 284257 / 50000) (ε := 1 / 1000000) (k :=
      6) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval [97.27, 98.39]. -/
private theorem anchor_3 : IndexAnchorOn 210 (5863 / 12500) (9727 / 100) (9839 / 100) := by
  exact
    IndexAnchorOn.of_check (b := 57029401 / 1250000) (δ := 571979 / 100000) (ε := 1 / 1000000) (k :=
      6) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval [98.39, 98.9]. -/
private theorem anchor_4 : IndexAnchorOn 210 (5863 / 12500) (9839 / 100) (989 / 10) := by
  exact
    IndexAnchorOn.of_check (b := 57686057 / 1250000) (δ := 573583 / 100000) (ε := 1 / 1000000) (k :=
      6) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval [98.9, 99]. -/
private theorem anchor_5 : IndexAnchorOn 210 (5863 / 12500) (989 / 10) (99) := by
  exact
    IndexAnchorOn.of_check (b := 5798507 / 125000) (δ := 143577 / 25000) (ε := 1 / 1000000) (k := 6)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The checked local corrections cover the small-index band [90, 99]. -/
public theorem interior_n22e_anchors : IndexAnchorOn 210 (5863 / 12500) 90 99 :=
  ((((anchor_1).join anchor_2 le_rfl).join anchor_3 le_rfl).join anchor_4 le_rfl).join anchor_5
    le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
