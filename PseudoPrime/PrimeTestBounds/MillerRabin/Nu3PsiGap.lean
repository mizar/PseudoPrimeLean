/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiGap
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Positive Chebyshev gap for NU3 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The finite Chebyshev comparison with error 0.81√t has a positive gap
throughout this radius interval. Exact endpoint checks certify its slope. -/
public theorem nu3_psi_gap_pos {r : ℝ} (ha : (36357 / 625) ≤ r) (hb : r ≤ (133309 / 1250)) :
    0 < interiorPsiGap (81 / 100) (12119 / 25000) 1300 r := by
  have hza :=
    Analysis.rationalLogIntervalCheck_sound
      (show
        Analysis.rationalLogIntervalCheck (36357 / 625) 6 48 (406339 / 100000) (4063391 / 1000000) =
          true
        by decide +kernel)
  have hzb :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (133309 / 1250) 7 48 0 (4669527 / 1000000) = true by
          decide +kernel)).2
  have hw :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 17 5 48 (2833213 / 1000000) (1416607 / 500000) = true
        by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hza hzb hw
  have htl : (1906751 / 250000) ≤ Real.sqrt ((36357 / 625) : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num only)
  have htu : Real.sqrt ((36357 / 625) : ℝ) ≤ (1525401 / 200000) :=
    (Real.sqrt_le_left (by norm_num only)).2 (by norm_num only)
  have hql : (824621 / 200000) ≤ Real.sqrt (17 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num only)
  have hqu : Real.sqrt (17 : ℝ) ≤ (2061553 / 500000) :=
    (Real.sqrt_le_left (by norm_num only)).2 (by norm_num only)
  have hbase : 0 < interiorPsiGap (81 / 100) (12119 / 25000) 1300 (36357 / 625) :=
    interior_psi_base_pos (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) hza.1 hza.2 (by norm_num only) hw.1 hw.2 hqu
      (by norm_num only) htl htu (by norm_num only) (by norm_num only)
  exact
    interior_psi_gap_pos (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) htl (by norm_num only) hza.1 hzb hw.2 hql (by norm_num only)
      (by norm_num only) hbase ha hb

end PseudoPrime.PrimeTestBounds.MillerRabin
