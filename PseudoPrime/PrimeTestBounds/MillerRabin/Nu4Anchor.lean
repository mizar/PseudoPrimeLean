/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Small-index anchors for NU4 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rational Taylor enclosure gives the common logarithm upper bound. -/
private theorem log_index_le : Real.log (2500 : ℝ) ≤ 782404602 / 100000000 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 2500 11 32 0 (782404602 / 100000000) = true by
          decide +kernel)).2
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The anchor on [220, 304.04] certifies the local shift at the left radius. -/
private theorem anchor_1 : IndexAnchorOn 2500 (48989 / 100000) 220 (7601 / 25) := by
  exact
    IndexAnchorOn.of_check (b := (538879 / 5000)) (δ := (698597 / 100000)) (ε := 1 / 1000000) (k :=
      7) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [304.04, 342] certifies the local shift at the left radius. -/
private theorem anchor_2 : IndexAnchorOn 2500 (48989 / 100000) (7601 / 25) 342 := by
  exact
    IndexAnchorOn.of_check (b := (372365389 / 2500000)) (δ := (749933 / 100000)) (ε := 1 / 1000000)
      (k := 7) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- Join the checked small-index anchors across their shared endpoints. -/
public theorem nu4_anchor : IndexAnchorOn 2500 (48989 / 100000) 220 342 := by
  have h1 := anchor_1
  exact h1.join anchor_2 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
