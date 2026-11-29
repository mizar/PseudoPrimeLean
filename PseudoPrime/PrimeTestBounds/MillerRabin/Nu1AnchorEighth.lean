/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu1AnchorLow

/-! # Small-index anchor at log 70.68 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rational Taylor enclosure gives the common logarithm upper bound. -/
private theorem log_index_le : Real.log (1850 : ℝ) ≤ 752294093 / 100000000 := by
  exact nu1_log_index_le

/-- The anchor on [70.68, 75.77] certifies the local shift at the left radius. -/
public theorem nu1_anchor_eighth : IndexAnchorOn 1850 (23979 / 50000) (1767 / 25) (7577 / 100) := by
  exact
    IndexAnchorOn.of_check (b := (42370893 / 1250000)) (δ := (265449 / 50000)) (ε := 1 / 1000000)
      (k := 5) (by norm_num only) (by norm_num only) (by norm_num only) log_index_le
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
