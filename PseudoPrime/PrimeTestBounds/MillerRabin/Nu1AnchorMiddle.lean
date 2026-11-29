/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor
import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu1AnchorLow
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu1AnchorEighth

/-! # Small-index anchors through log 90 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rational Taylor enclosure gives the common logarithm upper bound. -/
private theorem log_index_le : Real.log (1850 : ℝ) ≤ 752294093 / 100000000 := by
  exact nu1_log_index_le

/-- The anchor on [75.77, 80.44] certifies the local shift at the left radius. -/
private theorem anchor_2 : IndexAnchorOn 1850 (23979 / 50000) (7577 / 100) (2011 / 25) := by
  exact
    IndexAnchorOn.of_check (b := (181688883 / 5000000)) (δ := (33777 / 6250)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [80.44, 84.47] certifies the local shift at the left radius. -/
private theorem anchor_3 : IndexAnchorOn 1850 (23979 / 50000) (2011 / 25) (8447 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (48221769 / 1250000)) (δ := (548667 / 100000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [84.47, 87.78] certifies the local shift at the left radius. -/
private theorem anchor_4 : IndexAnchorOn 1850 (23979 / 50000) (8447 / 100) (4389 / 50) := by
  exact
    IndexAnchorOn.of_check (b := (202550613 / 5000000)) (δ := (277713 / 50000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [87.78, 90] certifies the local shift at the left radius. -/
private theorem anchor_5 : IndexAnchorOn 1850 (23979 / 50000) (4389 / 50) 90 := by
  exact
    IndexAnchorOn.of_check (b := (105243831 / 2500000)) (δ := (560759 / 100000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- Join the checked small-index anchors across their shared endpoints. -/
public theorem nu1_anchor_middle : IndexAnchorOn 1850 (23979 / 50000) (1767 / 25) 90 := by
  have h1 := nu1_anchor_eighth
  have h2 := h1.join anchor_2 le_rfl
  have h3 := h2.join anchor_3 le_rfl
  have h4 := h3.join anchor_4 le_rfl
  exact h4.join anchor_5 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
