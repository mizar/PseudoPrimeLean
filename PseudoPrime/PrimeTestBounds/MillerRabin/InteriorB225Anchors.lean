/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Local small-index anchors for B225 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm cap for the common index threshold. -/
private theorem index_log_le : Real.log (400 : ℝ) ≤ (119829291 / 20000000 : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound (N := 400) (j := 9) (n := 48) (lo := 0) (hi :=
        119829291 / 20000000) (by decide +kernel)).2

/-- The local correction on the log interval `[46.6, 67.48]`. -/
private theorem anchor_1 : IndexAnchorOn 400 (23717 / 50000) (233 / 5) (1687 / 25) := by
  exact
    IndexAnchorOn.of_check (b := 5526061 / 250000) (δ := 236379 / 50000) (ε := 1 / 1000000) (k := 5)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[67.48, 87.08]`. -/
private theorem anchor_2 : IndexAnchorOn 400 (23717 / 50000) (1687 / 25) (2177 / 25) := by
  exact
    IndexAnchorOn.of_check (b := 40010579 / 1250000) (δ := 130767 / 25000) (ε := 1 / 1000000) (k :=
      5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[87.08, 90]`. -/
private theorem anchor_3 : IndexAnchorOn 400 (23717 / 50000) (2177 / 25) (90) := by
  exact
    IndexAnchorOn.of_check (b := 51631909 / 1250000) (δ := 558121 / 100000) (ε := 1 / 1000000) (k :=
      5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchors cover the complete small-index band. -/
public theorem interior_b225_anchors : IndexAnchorOn 400 (23717 / 50000) (233 / 5) 90 :=
  ((anchor_1).join anchor_2 le_rfl).join anchor_3 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
