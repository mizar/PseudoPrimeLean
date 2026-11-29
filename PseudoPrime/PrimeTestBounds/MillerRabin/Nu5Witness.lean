/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorRhInterval
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu5RhGap
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu5Anchor
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Nonuniform witnesses on the NU5 interval -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, an odd nonuniform composite on [73, 423] has a prime witness
at coefficient 0.245 using the explicit analytic ψ lower bound. -/
public theorem nu5_witness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hu : ¬UniformKorseltTriple n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : (73 : ℝ) ≤ Real.log n) (hU : Real.log n ≤ (423 : ℝ)) :
    HasRejectingPrime n ((49 / 200 : ℝ) * Real.log n ^ 2) := by
  have hlog : Real.log ((20937231 / 100000 : ℝ) ^ 2) ≤ 16 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck ((20937231 / 100000) ^ 2) 16 32 0 16 = true by
            decide +kernel)).2
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h
  have he : (49497 / 100000 : ℝ) * 423 = 20937231 / 100000 := by norm_num only
  apply
    exists_reject_on_rh_interval (J := 20000) (s := 49497 / 100000) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only)
      (by
        rw [he]; exact hlog)
      ?_ nu5_anchor hn ho hc hu hg hL hU
  intro r hr
  exact nu5_rh_gap_pos (by linarith only [hr.1]) (by linarith only [hr.2])

end PseudoPrime.PrimeTestBounds.MillerRabin
