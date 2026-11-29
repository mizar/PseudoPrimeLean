/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Local small-index anchors for N23P -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm cap for the common index threshold. -/
private theorem index_log_le : Real.log (280 : ℝ) ≤ (563478961 / 100000000 : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound (N := 280) (j := 9) (n := 48) (lo := 0) (hi :=
        563478961 / 100000000) (by decide +kernel)).2

/-- The local correction on the log interval `[120, 158.24]`. -/
private theorem anchor_1 : IndexAnchorOn 280 (23979 / 50000) (120) (3956 / 25) := by
  exact
    IndexAnchorOn.of_check (b := 71937 / 1250) (δ := 604893 / 100000) (ε := 1 / 1000000) (k := 6)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[158.24, 178.02]`. -/
private theorem anchor_2 : IndexAnchorOn 280 (23979 / 50000) (3956 / 25) (8901 / 50) := by
  exact
    IndexAnchorOn.of_check (b := 23715231 / 312500) (δ := 645283 / 100000) (ε := 1 / 1000000) (k :=
      6) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[178.02, 186.65]`. -/
private theorem anchor_3 : IndexAnchorOn 280 (23979 / 50000) (8901 / 50) (3733 / 20) := by
  exact
    IndexAnchorOn.of_check (b := 213437079 / 2500000) (δ := 331457 / 50000) (ε := 1 / 1000000) (k :=
      7) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[186.65, 190]`. -/
private theorem anchor_4 : IndexAnchorOn 280 (23979 / 50000) (3733 / 20) (190) := by
  exact
    IndexAnchorOn.of_check (b := 89513607 / 1000000) (δ := 670077 / 100000) (ε := 1 / 1000000) (k :=
      7) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchors cover the complete small-index band. -/
public theorem interior_n23p_anchors : IndexAnchorOn 280 (23979 / 50000) (120) 190 :=
  (((anchor_1).join anchor_2 le_rfl).join anchor_3 le_rfl).join anchor_4 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
