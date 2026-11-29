/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Small-index anchors for NU6 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rational Taylor enclosure gives the common logarithm upper bound. -/
private theorem log_index_le : Real.log (33000 : ℝ) ≤ 1040426285 / 100000000 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 33000 15 32 0 (1040426285 / 100000000) = true by
          decide +kernel)).2
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The anchor on [68, 107.16] certifies the local shift at the left radius. -/
private theorem anchor_1 : IndexAnchorOn 33000 (49899 / 100000) 68 (2679 / 25) := by
  exact
    IndexAnchorOn.of_check (b := (848283 / 25000)) (δ := (265519 / 50000)) (ε := 1 / 1000000) (k :=
      5) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [107.16, 513] certifies the local shift at the left radius. -/
private theorem anchor_2 : IndexAnchorOn 33000 (49899 / 100000) (2679 / 25) 513 := by
  exact
    IndexAnchorOn.of_check (b := (133679421 / 2500000)) (δ := (297193 / 50000)) (ε := 1 / 1000000)
      (k := 6) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- Join the checked small-index anchors across their shared endpoints. -/
public theorem nu6_anchor : IndexAnchorOn 33000 (49899 / 100000) 68 513 := by
  have h1 := anchor_1
  exact h1.join anchor_2 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
