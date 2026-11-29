/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Small-index anchors through log 70.68 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rational Taylor enclosure gives the common logarithm upper bound. -/
public theorem nu1_log_index_le : Real.log (1850 : ℝ) ≤ 752294093 / 100000000 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 1850 11 32 0 (752294093 / 100000000) = true by
          decide +kernel)).2
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The anchor on [46.6, 48.03] certifies the local shift at the left radius. -/
private theorem anchor_1 : IndexAnchorOn 1850 (23979 / 50000) (233 / 5) (4803 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (5587107 / 250000)) (δ := (118563 / 25000)) (ε := 1 / 1000000)
      (k := 4) (by norm_num only) (by norm_num only) (by norm_num only) nu1_log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [48.03, 50.04] certifies the local shift at the left radius. -/
private theorem anchor_2 : IndexAnchorOn 1850 (23979 / 50000) (4803 / 100) (1251 / 25) := by
  exact
    IndexAnchorOn.of_check (b := (115171137 / 5000000)) (δ := (11959 / 2500)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) nu1_log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [50.04, 52.77] certifies the local shift at the left radius. -/
private theorem anchor_3 : IndexAnchorOn 1850 (23979 / 50000) (1251 / 25) (5277 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (29997729 / 1250000)) (δ := (60491 / 12500)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) nu1_log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [52.77, 56.3] certifies the local shift at the left radius. -/
private theorem anchor_4 : IndexAnchorOn 1850 (23979 / 50000) (5277 / 100) (563 / 10) := by
  exact
    IndexAnchorOn.of_check (b := (126537183 / 5000000)) (δ := (245569 / 50000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) nu1_log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [56.3, 60.6] certifies the local shift at the left radius. -/
private theorem anchor_5 : IndexAnchorOn 1850 (23979 / 50000) (563 / 10) (303 / 5) := by
  exact
    IndexAnchorOn.of_check (b := (13500177 / 500000)) (δ := (19997 / 4000)) (ε := 1 / 1000000) (k :=
      5) (by norm_num only) (by norm_num only) (by norm_num only) nu1_log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [60.6, 65.5] certifies the local shift at the left radius. -/
private theorem anchor_6 : IndexAnchorOn 1850 (23979 / 50000) (303 / 5) (131 / 2) := by
  exact
    IndexAnchorOn.of_check (b := (7265637 / 250000)) (δ := (254961 / 50000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) nu1_log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [65.5, 70.68] certifies the local shift at the left radius. -/
private theorem anchor_7 : IndexAnchorOn 1850 (23979 / 50000) (131 / 2) (1767 / 25) := by
  exact
    IndexAnchorOn.of_check (b := (3141249 / 100000)) (δ := (104101 / 20000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) nu1_log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- Join the checked small-index anchors across their shared endpoints. -/
public theorem nu1_anchor_low : IndexAnchorOn 1850 (23979 / 50000) (233 / 5) (1767 / 25) := by
  have h1 := anchor_1
  have h2 := h1.join anchor_2 le_rfl
  have h3 := h2.join anchor_3 le_rfl
  have h4 := h3.join anchor_4 le_rfl
  have h5 := h4.join anchor_5 le_rfl
  have h6 := h5.join anchor_6 le_rfl
  exact h6.join anchor_7 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
