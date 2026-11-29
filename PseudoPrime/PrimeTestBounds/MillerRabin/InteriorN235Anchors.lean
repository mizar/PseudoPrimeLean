/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Local small-index anchors for N235 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm cap for the common index threshold. -/
private theorem index_log_le : Real.log (310 : ℝ) ≤ (57365723 / 10000000 : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound (N := 310) (j := 9) (n := 48) (lo := 0) (hi :=
        57365723 / 10000000) (by decide +kernel)).2

/-- The local correction on the log interval `[190, 254.31]`. -/
private theorem anchor_1 : IndexAnchorOn 310 (12119 / 25000) (190) (25431 / 100) := by
  exact
    IndexAnchorOn.of_check (b := 230261 / 2500) (δ := 134883 / 20000) (ε := 1 / 1000000) (k := 7)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[254.31, 280]`. -/
private theorem anchor_2 : IndexAnchorOn 310 (12119 / 25000) (25431 / 100) (280) := by
  exact
    IndexAnchorOn.of_check (b := 308198289 / 2500000) (δ := 719671 / 100000) (ε := 1 / 1000000)
      (k := 7) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchors cover the complete small-index band. -/
public theorem interior_n235_anchors : IndexAnchorOn 310 (12119 / 25000) (190) 280 :=
  (anchor_1).join anchor_2 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
