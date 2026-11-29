/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Local small-index anchors for N225 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm cap for the common index threshold. -/
private theorem index_log_le : Real.log (260 : ℝ) ≤ (139017041 / 25000000 : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound (N := 260) (j := 9) (n := 48) (lo := 0) (hi :=
        139017041 / 25000000) (by decide +kernel)).2

/-- The local correction on the log interval `[90, 110.92]`. -/
private theorem anchor_1 : IndexAnchorOn 260 (23717 / 50000) (90) (2773 / 25) := by
  exact
    IndexAnchorOn.of_check (b := 213453 / 5000) (δ := 112541 / 20000) (ε := 1 / 1000000) (k := 6)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[110.92, 122.37]`. -/
private theorem anchor_2 : IndexAnchorOn 260 (23717 / 50000) (2773 / 25) (12237 / 100) := by
  exact
    IndexAnchorOn.of_check (b := 65767241 / 1250000) (δ := 118417 / 20000) (ε := 1 / 1000000) (k :=
      6) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[122.37, 127.85]`. -/
private theorem anchor_3 : IndexAnchorOn 260 (23717 / 50000) (12237 / 100) (2557 / 20) := by
  exact
    IndexAnchorOn.of_check (b := 290224929 / 5000000) (δ := 151531 / 25000) (ε := 1 / 1000000) (k :=
      6) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The local correction on the log interval `[127.85, 130]`. -/
private theorem anchor_4 : IndexAnchorOn 260 (23717 / 50000) (2557 / 20) (130) := by
  exact
    IndexAnchorOn.of_check (b := 60644369 / 1000000) (δ := 153109 / 25000) (ε := 1 / 1000000) (k :=
      6) (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- The anchors cover the complete small-index band. -/
public theorem interior_n225_anchors : IndexAnchorOn 260 (23717 / 50000) (90) 130 :=
  (((anchor_1).join anchor_2 le_rfl).join anchor_3 le_rfl).join anchor_4 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
