/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorRhGap
import PseudoPrime.Analysis.LogTaylorBounds

/-! # The retained-term RH comparison for NU5 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The left endpoint and the derivative lower bound certify a positive RH
gap throughout the NU5 radius interval. -/
public theorem nu5_rh_gap_pos {r : ℝ} (ha : (3613281 / 100000) ≤ r) (hb : r ≤ (20937231 / 100000)) :
    0 < interiorRhGap (49497 / 100000) 20000 r := by
  have hza :=
    Analysis.rationalLogIntervalCheck_sound
      (show
        Analysis.rationalLogIntervalCheck (3613281 / 100000) 6 48 (3587201 / 1000000)
            (1793601 / 500000) =
          true
        by decide +kernel)
  have hzb :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (20937231 / 100000) 8 48 0 (1068823 / 200000) = true
          by decide +kernel)).2
  have hw :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 16 4 16 (693147 / 250000) 4 = true by
          decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hza hzb hw
  have htl : (6011057 / 1000000) ≤ Real.sqrt ((3613281 / 100000) : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num only)
  have htu : Real.sqrt ((3613281 / 100000) : ℝ) ≤ (3005529 / 500000) :=
    (Real.sqrt_le_left (by norm_num only)).2 (by norm_num only)
  have hbase : 0 < interiorRhGap (49497 / 100000) 20000 (3613281 / 100000) :=
    interior_rh_base_pos (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      hza.1 hza.2 hw htl htu (by norm_num only) (by norm_num only) (by norm_num only)
  exact
    interior_rh_gap_pos (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      htl (by norm_num only) hza.1 hzb (by norm_num only) (by norm_num only) hbase ha hb

end PseudoPrime.PrimeTestBounds.MillerRabin
