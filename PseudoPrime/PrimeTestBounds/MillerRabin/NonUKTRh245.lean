/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientBoundOn
public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorRhInterval

/-! # The retained-term RH comparison for RH245 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The left endpoint and the derivative lower bound certify a positive RH
gap throughout the RH245 radius interval. -/
private theorem rh245_gap_pos {r : ℝ} (ha : (8463987 / 50000) ≤ r) (hb : r ≤ (32816511 / 100000)) :
    0 < interiorRhGap (49497 / 100000) 5000 r := by
  have hza :=
    Analysis.rationalLogIntervalCheck_sound
      (show
        Analysis.rationalLogIntervalCheck (8463987 / 50000) 9 48 (5131552 / 1000000)
            (5131553 / 1000000) =
          true
        by decide +kernel)
  have hzb :=
    (Analysis.rationalLogIntervalCheck_sound
        (show
          Analysis.rationalLogIntervalCheck (32816511 / 100000) 9 48 0 (5793517 / 1000000) = true by
          decide +kernel)).2
  have hw :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 16 4 16 (693147 / 250000) 4 = true by
          decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hza hzb hw
  have htl : (13010754 / 1000000) ≤ Real.sqrt ((8463987 / 50000) : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num only)
  have htu : Real.sqrt ((8463987 / 50000) : ℝ) ≤ (13010755 / 1000000) :=
    (Real.sqrt_le_left (by norm_num only)).2 (by norm_num only)
  have hbase : 0 < interiorRhGap (49497 / 100000) 5000 (8463987 / 50000) :=
    interior_rh_base_pos (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      hza.1 hza.2 hw htl htu (by norm_num only) (by norm_num only) (by norm_num only)
  exact
    interior_rh_gap_pos (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      htl (by norm_num only) hza.1 hzb (by norm_num only) (by norm_num only) hbase ha hb

/-- The checked local shift covers the part below the index threshold. -/
private theorem rh245_anchor : IndexAnchorOn 5000 (49497 / 100000) 342 663 := by
  have hlog : Real.log (5000 : ℝ) ≤ 851719320 / 100000000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Analysis.rationalLogIntervalCheck_sound (N := 5000) (j := 13) (n := 48) (lo := 0) (hi :=
          851719320 / 100000000) (by decide +kernel)).2
  exact
    IndexAnchorOn.of_check (b := 8463987 / 50000) (δ := 192701 / 25000) (ε := 1 / 1000000) (k := 7)
      (by norm_num only) (by norm_num only) (by norm_num only) hlog (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- GRH gives a rejecting prime with coefficient `49 / 200` on the full log band
for an odd nonuniform composite, using the analytic Chebyshev estimate. -/
public theorem nonukt_rh245 : BoundOn (fun n ↦ ¬UniformKorseltTriple n) (49 / 200) 342 663 := by
  have hlog : Real.log ((32816511 / 100000 : ℝ) ^ 2) ≤ 16 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck ((32816511 / 100000) ^ 2) 17 32 0 16 = true by
            decide +kernel)).2
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h
  intro n hn ho hc hu hg hL hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hL hU ⊢
  apply
    exists_reject_on_rh_interval (J := 5000) (s := 49497 / 100000) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only)
      (by
        convert hlog using 2; norm_num only)
      ?_ rh245_anchor hn ho hc hu hg hL hU
  intro r hr
  exact rh245_gap_pos (by linarith only [hr.1]) (by linarith only [hr.2])

end PseudoPrime.PrimeTestBounds.MillerRabin
