/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Small-index anchors through log 120 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rational Taylor enclosure gives the common logarithm upper bound. -/
private theorem log_index_le : Real.log (1300 : ℝ) ≤ 717011955 / 100000000 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 1300 10 32 0 (717011955 / 100000000) = true by
          decide +kernel)).2
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The anchor on [90, 100.73] certifies the local shift at the left radius. -/
private theorem anchor_1 : IndexAnchorOn 1300 (23979 / 50000) 90 (10073 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (215811 / 5000)) (δ := (282117 / 50000)) (ε := 1 / 1000000) (k :=
      5) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [100.73, 108.46] certifies the local shift at the left radius. -/
private theorem anchor_2 : IndexAnchorOn 1300 (23979 / 50000) (10073 / 100) (5423 / 50) := by
  exact
    IndexAnchorOn.of_check (b := (241540467 / 5000000)) (δ := (580007 / 100000)) (ε := 1 / 1000000)
      (k := 6) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [108.46, 113.58] certifies the local shift at the left radius. -/
private theorem anchor_3 : IndexAnchorOn 1300 (23979 / 50000) (5423 / 50) (5679 / 50) := by
  exact
    IndexAnchorOn.of_check (b := (130038117 / 2500000)) (δ := (29523 / 5000)) (ε := 1 / 1000000)
      (k := 6) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [113.58, 116.79] certifies the local shift at the left radius. -/
private theorem anchor_4 : IndexAnchorOn 1300 (23979 / 50000) (5679 / 50) (11679 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (136176741 / 2500000)) (δ := (18657 / 3125)) (ε := 1 / 1000000)
      (k := 6) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [116.79, 118.74] certifies the local shift at the left radius. -/
private theorem anchor_5 : IndexAnchorOn 1300 (23979 / 50000) (11679 / 100) (5937 / 50) := by
  exact
    IndexAnchorOn.of_check (b := (280050741 / 5000000)) (δ := (300503 / 50000)) (ε := 1 / 1000000)
      (k := 6) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [118.74, 119.9] certifies the local shift at the left radius. -/
private theorem anchor_6 : IndexAnchorOn 1300 (23979 / 50000) (5937 / 50) (1199 / 10) := by
  exact
    IndexAnchorOn.of_check (b := (142363323 / 2500000)) (δ := (301689 / 50000)) (ε := 1 / 1000000)
      (k := 6) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [119.9, 120] certifies the local shift at the left radius. -/
private theorem anchor_7 : IndexAnchorOn 1300 (23979 / 50000) (1199 / 10) 120 := by
  exact
    IndexAnchorOn.of_check (b := (28750821 / 500000)) (δ := (604773 / 100000)) (ε := 1 / 1000000)
      (k := 6) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- Join the checked small-index anchors across their shared endpoints. -/
public theorem nu2_anchor : IndexAnchorOn 1300 (23979 / 50000) 90 120 := by
  have h1 := anchor_1
  have h2 := h1.join anchor_2 le_rfl
  have h3 := h2.join anchor_3 le_rfl
  have h4 := h3.join anchor_4 le_rfl
  have h5 := h4.join anchor_5 le_rfl
  have h6 := h5.join anchor_6 le_rfl
  exact h6.join anchor_7 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
