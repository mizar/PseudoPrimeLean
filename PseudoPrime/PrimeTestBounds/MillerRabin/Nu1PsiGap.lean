/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiGap
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Positive Chebyshev gap for NU1 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The finite Chebyshev comparison with error 0.81√t has a positive gap
throughout this radius interval. Exact endpoint checks certify its slope. -/
public theorem nu1_psi_gap_pos {r : ℝ} (ha : (5587107 / 250000) ≤ r) (hb : r ≤ (215811 / 5000)) :
    0 < interiorPsiGap (81 / 100) (23979 / 50000) 1850 r := by
  have hza :=
    Analysis.rationalLogIntervalCheck_sound
      (show
        Analysis.rationalLogIntervalCheck (5587107 / 250000) 5 48 (621351 / 200000)
            (776689 / 250000) =
          true
        by decide +kernel)
  have hzb :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (215811 / 5000) 6 48 0 (1882483 / 500000) = true by
          decide +kernel)).2
  have hw :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 17 5 48 (2833213 / 1000000) (1416607 / 500000) = true
        by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hza hzb hw
  have htl : (1181853 / 250000) ≤ Real.sqrt ((5587107 / 250000) : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num only)
  have htu : Real.sqrt ((5587107 / 250000) : ℝ) ≤ (4727413 / 1000000) :=
    (Real.sqrt_le_left (by norm_num only)).2 (by norm_num only)
  have hql : (824621 / 200000) ≤ Real.sqrt (17 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num only)
  have hqu : Real.sqrt (17 : ℝ) ≤ (2061553 / 500000) :=
    (Real.sqrt_le_left (by norm_num only)).2 (by norm_num only)
  have hbase : 0 < interiorPsiGap (81 / 100) (23979 / 50000) 1850 (5587107 / 250000) :=
    interior_psi_base_pos (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) hza.1 hza.2 (by norm_num only) hw.1 hw.2 hqu
      (by norm_num only) htl htu (by norm_num only) (by norm_num only)
  exact
    interior_psi_gap_pos (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) htl (by norm_num only) hza.1 hzb hw.2 hql (by norm_num only)
      (by norm_num only) hbase ha hb

end PseudoPrime.PrimeTestBounds.MillerRabin
