/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Local small-index anchors for N225E -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm cap for the shared index threshold. -/
private theorem index_log_le : Real.log (215 : ℝ) ≤ 53707 / 10000 := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound (N := 215) (j := 8) (n := 16) (lo := 0) (hi :=
        53707 / 10000) (by decide +kernel)).2

/-- The local correction on the log interval [130, 134.96]. -/
private theorem anchor_1 : IndexAnchorOn 215 (23717 / 50000) (130) (3374 / 25) := by
  exact
    IndexAnchorOn.of_check (b := 308321 / 5000) (δ := 19214 / 3125) (ε := 1 / 1000000) (k := 6)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval [134.96, 137.07]. -/
private theorem anchor_2 : IndexAnchorOn 215 (23717 / 50000) (3374 / 25) (13707 / 100) := by
  exact
    IndexAnchorOn.of_check (b := 40010579 / 625000) (δ := 15507 / 2500) (ε := 1 / 1000000) (k := 6)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval [137.07, 137.95]. -/
private theorem anchor_3 : IndexAnchorOn 215 (23717 / 50000) (13707 / 100) (2759 / 20) := by
  exact
    IndexAnchorOn.of_check (b := 325088919 / 5000000) (δ := 311269 / 50000) (ε := 1 / 1000000) (k :=
      6) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval [137.95, 138]. -/
private theorem anchor_4 : IndexAnchorOn 215 (23717 / 50000) (2759 / 20) (138) := by
  exact
    IndexAnchorOn.of_check (b := 65435203 / 1000000) (δ := 623471 / 100000) (ε := 1 / 1000000) (k :=
      6) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The checked local corrections cover the small-index band [130, 138]. -/
public theorem interior_n225e_anchors : IndexAnchorOn 215 (23717 / 50000) 130 138 :=
  (((anchor_1).join anchor_2 le_rfl).join anchor_3 le_rfl).join anchor_4 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
