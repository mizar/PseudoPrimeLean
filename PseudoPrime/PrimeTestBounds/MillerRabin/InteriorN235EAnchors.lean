/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Local small-index anchors for N235E -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm cap for the common index threshold. -/
private theorem index_log_le : Real.log (310 : ℝ) ≤ (573657230 / 100000000) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound (N := 310) (j := 8) (n := 16) (lo := 0) (hi :=
        (573657230 / 100000000)) (by decide +kernel)).2

/-- The checked local correction covers the small-index band [280, 283]. -/
public theorem interior_n235e_anchors : IndexAnchorOn 310 (12119 / 25000) 280 283 := by
  exact
    IndexAnchorOn.of_check (b := 84833 / 625) (δ := 367491 / 50000) (ε := 1 / 1000000) (k := 7)
      (by norm_num only) (by norm_num only) (by norm_num only) index_log_le (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
