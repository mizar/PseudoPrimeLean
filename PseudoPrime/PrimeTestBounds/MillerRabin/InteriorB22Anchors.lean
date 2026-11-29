/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Local small-index anchors for B22 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm cap for the common index threshold. -/
private theorem index_log_le : Real.log (450 : ℝ) ≤ (610924759 / 100000000) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound (N := 450) (j := 9) (n := 48) (lo := 0) (hi :=
        (610924759 / 100000000)) (by decide +kernel)).2

/-- The local correction on the log interval `[46.6, 53.53]`. -/
private theorem anchor_1 : IndexAnchorOn 450 (5863 / 12500) (233 / 5) (5353 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (1366079 / 62500)) (δ := (471229 / 100000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[53.53, 55]`. -/
private theorem anchor_2 : IndexAnchorOn 450 (5863 / 12500) (5353 / 100) 55 := by
  exact
    IndexAnchorOn.of_check (b := (31384639 / 1250000)) (δ := (245031 / 50000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The checked local corrections cover the complete small-index band. -/
public theorem interior_b22_anchors : IndexAnchorOn 450 (5863 / 12500) (233 / 5) 55 :=
  (anchor_1).join anchor_2 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
