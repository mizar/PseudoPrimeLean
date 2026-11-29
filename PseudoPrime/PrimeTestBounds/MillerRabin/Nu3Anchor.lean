/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Small-index anchors for NU3 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rational Taylor enclosure gives the common logarithm upper bound. -/
private theorem log_index_le : Real.log (1300 : ℝ) ≤ 717011955 / 100000000 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 1300 10 32 0 (717011955 / 100000000) = true by
          decide +kernel)).2
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The anchor on [120, 162.67] certifies the local shift at the left radius. -/
private theorem anchor_1 : IndexAnchorOn 1300 (12119 / 25000) 120 (16267 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (36357 / 625)) (δ := (151609 / 25000)) (ε := 1 / 1000000) (k := 6)
      (by norm_num only) (by norm_num only) (by norm_num only) log_index_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [162.67, 191.91] certifies the local shift at the left radius. -/
private theorem anchor_2 : IndexAnchorOn 1300 (12119 / 25000) (16267 / 100) (19191 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (197139773 / 2500000)) (δ := (130199 / 20000)) (ε := 1 / 1000000)
      (k := 6) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [191.91, 208.28] certifies the local shift at the left radius. -/
private theorem anchor_3 : IndexAnchorOn 1300 (12119 / 25000) (19191 / 100) (5207 / 25) := by
  exact
    IndexAnchorOn.of_check (b := (232575729 / 2500000)) (δ := (33797 / 5000)) (ε := 1 / 1000000)
      (k := 7) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [208.28, 216.51] certifies the local shift at the left radius. -/
private theorem anchor_4 : IndexAnchorOn 1300 (12119 / 25000) (5207 / 25) (21651 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (63103633 / 625000)) (δ := (172123 / 25000)) (ε := 1 / 1000000)
      (k := 7) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchor on [216.51, 220] certifies the local shift at the left radius. -/
private theorem anchor_5 : IndexAnchorOn 1300 (12119 / 25000) (21651 / 100) 220 := by
  exact
    IndexAnchorOn.of_check (b := (262388469 / 2500000)) (δ := (694481 / 100000)) (ε := 1 / 1000000)
      (k := 7) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- Join the checked small-index anchors across their shared endpoints. -/
public theorem nu3_anchor : IndexAnchorOn 1300 (12119 / 25000) 120 220 := by
  have h1 := anchor_1
  have h2 := h1.join anchor_2 le_rfl
  have h3 := h2.join anchor_3 le_rfl
  have h4 := h3.join anchor_4 le_rfl
  exact h4.join anchor_5 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
