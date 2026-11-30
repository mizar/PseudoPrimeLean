/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientBoundOn
public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorRhInterval

/-! # The retained-term RH comparison for RH24 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The left endpoint and the derivative lower bound certify a positive RH
gap throughout the RH24 radius interval. -/
private theorem rh24_gap_pos {r : ℝ} (ha : (342923 / 2500) ≤ r) (hb : r ≤ (5241823 / 31250)) :
    0 < interiorRhGap (48989 / 100000) 2400 r := by
  have hza :=
    Analysis.rationalLogIntervalCheck_sound
      (show
        Analysis.rationalLogIntervalCheck (342923 / 2500) 8 48 (4921215 / 1000000)
            (4921216 / 1000000) =
          true
        by decide +kernel)
  have hzb :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (5241823 / 31250) 8 48 0 (5122406 / 1000000) = true
          by decide +kernel)).2
  have hw :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 16 4 16 (693147 / 250000) 4 = true by
          decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hza hzb hw
  have htl : (11711925 / 1000000) ≤ Real.sqrt ((342923 / 2500) : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num only)
  have htu : Real.sqrt ((342923 / 2500) : ℝ) ≤ (11711926 / 1000000) :=
    (Real.sqrt_le_left (by norm_num only)).2 (by norm_num only)
  have hbase : 0 < interiorRhGap (48989 / 100000) 2400 (342923 / 2500) :=
    interior_rh_base_pos (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      hza.1 hza.2 hw htl htu (by norm_num only) (by norm_num only) (by norm_num only)
  exact
    interior_rh_gap_pos (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      htl (by norm_num only) hza.1 hzb (by norm_num only) (by norm_num only) hbase ha hb

/-- The checked local shift covers the part below the index threshold. -/
private theorem rh24_anchor : IndexAnchorOn 2400 (48989 / 100000) 280 (1712 / 5) := by
  have hlog : Real.log (2400 : ℝ) ≤ 778322402 / 100000000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Analysis.rationalLogIntervalCheck_sound (N := 2400) (j := 12) (n := 48) (lo := 0) (hi :=
          778322402 / 100000000) (by decide +kernel)).2
  exact
    IndexAnchorOn.of_check (b := 342923 / 2500) (δ := 736667 / 100000) (ε := 1 / 1000000) (k := 7)
      (by norm_num only) (by norm_num only) (by norm_num only) hlog (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by decide +kernel)

/-- GRH gives a rejecting prime with coefficient `6 / 25` on the full log band
for an odd nonuniform composite, using the analytic Chebyshev estimate. -/
public theorem nonukt_rh24_ext :
    BoundOn (fun n ↦ ¬UniformKorseltTriple n) (6 / 25) 280 (1712 / 5) := by
  have hlog : Real.log ((5241823 / 31250 : ℝ) ^ 2) ≤ 16 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck ((5241823 / 31250) ^ 2) 15 32 0 16 = true by
            decide +kernel)).2
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h
  intro n hn ho hc hu hg hL hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hL hU ⊢
  apply
    exists_reject_on_rh_interval (J := 2400) (s := 48989 / 100000) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only)
      (by
        convert hlog using 2; norm_num only)
      ?_ rh24_anchor hn ho hc hu hg hL hU
  intro r hr
  exact rh24_gap_pos (by linarith only [hr.1]) (by linarith only [hr.2])

/-- Restrict the RH comparison to the original log band [280, 342]. -/
public theorem nonukt_rh24 : BoundOn (fun n ↦ ¬UniformKorseltTriple n) (6 / 25) 280 342 :=
  nonukt_rh24_ext.restrict le_rfl (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
