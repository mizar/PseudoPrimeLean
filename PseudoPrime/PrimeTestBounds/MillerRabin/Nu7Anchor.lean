/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Small-index anchors for NU7 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rational Taylor enclosure gives the common logarithm upper bound. -/
private theorem log_index_le : Real.log (2500 : ℝ) ≤ 782404602 / 100000000 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 2500 11 32 0 (782404602 / 100000000) = true by
          decide +kernel)).2
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The anchor on [35, 46.23] certifies the local shift at the left radius. -/
private theorem anchor_1 : IndexAnchorOn 2500 (48989 / 100000) 35 (4623 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (342923 / 20000)) (δ := (109489 / 25000)) (ε := 1 / 1000000) (k :=
      4) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [46.23, 83.92] certifies the local shift at the left radius. -/
private theorem anchor_2 : IndexAnchorOn 2500 (48989 / 100000) (4623 / 100) (2098 / 25) := by
  exact
    IndexAnchorOn.of_check (b := (226476147 / 10000000)) (δ := (23803 / 5000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [83.92, 164.44] certifies the local shift at the left radius. -/
private theorem anchor_3 : IndexAnchorOn 2500 (48989 / 100000) (2098 / 25) (4111 / 25) := by
  exact
    IndexAnchorOn.of_check (b := (51389461 / 1250000)) (δ := (557469 / 100000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [164.44, 260.11] certifies the local shift at the left radius. -/
private theorem anchor_4 : IndexAnchorOn 2500 (48989 / 100000) (4111 / 25) (26011 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (201393779 / 2500000)) (δ := (654187 / 100000)) (ε := 1 / 1000000)
      (k := 6) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [260.11, 330.06] certifies the local shift at the left radius. -/
private theorem anchor_5 : IndexAnchorOn 2500 (48989 / 100000) (26011 / 100) (16503 / 50) := by
  exact
    IndexAnchorOn.of_check (b := (1274252879 / 10000000)) (δ := (724913 / 100000)) (ε :=
      1 / 1000000) (k := 7) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [330.06, 342] certifies the local shift at the left radius. -/
private theorem anchor_6 : IndexAnchorOn 2500 (48989 / 100000) (16503 / 50) 342 := by
  exact
    IndexAnchorOn.of_check (b := (808465467 / 5000000)) (δ := (763289 / 100000)) (ε := 1 / 1000000)
      (k := 7) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The six checked anchors cover the independent 0.24 square-factor route. -/
public theorem nu7_anchor : IndexAnchorOn 2500 (48989 / 100000) 35 342 := by
  have h2 := anchor_1.join anchor_2 le_rfl
  have h3 := h2.join anchor_3 le_rfl
  have h4 := h3.join anchor_4 le_rfl
  have h5 := h4.join anchor_5 le_rfl
  exact h5.join anchor_6 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
