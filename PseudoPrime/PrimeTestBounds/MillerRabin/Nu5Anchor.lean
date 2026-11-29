/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Small-index anchors for NU5 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rational Taylor enclosure gives the common logarithm upper bound. -/
private theorem log_index_le : Real.log (20000 : ℝ) ≤ 990348756 / 100000000 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 20000 14 32 0 (990348756 / 100000000) = true by
          decide +kernel)).2
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The anchor on [73, 88.42] certifies the local shift at the left radius. -/
private theorem anchor_1 : IndexAnchorOn 20000 (49497 / 100000) 73 (4421 / 50) := by
  exact
    IndexAnchorOn.of_check (b := (3613281 / 100000)) (δ := (107931 / 20000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [88.42, 141.13] certifies the local shift at the left radius. -/
private theorem anchor_2 : IndexAnchorOn 20000 (49497 / 100000) (4421 / 50) (14113 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (218826237 / 5000000)) (δ := (70771 / 12500)) (ε := 1 / 1000000)
      (k := 6) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [141.13, 274.07] certifies the local shift at the left radius. -/
private theorem anchor_3 : IndexAnchorOn 20000 (49497 / 100000) (14113 / 100) (27407 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (698551161 / 10000000)) (δ := (7913 / 1250)) (ε := 1 / 1000000)
      (k := 6) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [274.07, 423] certifies the local shift at the left radius. -/
private theorem anchor_4 : IndexAnchorOn 20000 (49497 / 100000) (27407 / 100) 423 := by
  exact
    IndexAnchorOn.of_check (b := (1356564279 / 10000000)) (δ := (734891 / 100000)) (ε :=
      1 / 1000000) (k := 7) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- Join the checked small-index anchors across their shared endpoints. -/
public theorem nu5_anchor : IndexAnchorOn 20000 (49497 / 100000) 73 423 := by
  have h1 := anchor_1
  have h2 := h1.join anchor_2 le_rfl
  have h3 := h2.join anchor_3 le_rfl
  exact h3.join anchor_4 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
