/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiInterval
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu2PsiGap
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu2Anchor
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply3500
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Nonuniform witnesses on the NU2 interval -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, each odd nonuniform composite on [90, 120] has a
prime witness at coefficient 0.23. The finite ψ supply is below 3500. -/
public theorem nu2_witness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hu : ¬UniformKorseltTriple n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : (90 : ℝ) ≤ Real.log n) (hU : Real.log n ≤ (120 : ℝ)) :
    HasRejectingPrime n ((23 / 100 : ℝ) * Real.log n ^ 2) := by
  have hlog : Real.log ((71937 / 1250 : ℝ) ^ 2) ≤ 16 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck ((71937 / 1250) ^ 2) 12 32 0 16 = true by
            decide +kernel)).2
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h
  have he : (23979 / 50000 : ℝ) * (120) = 71937 / 1250 := by norm_num only
  apply
    exists_reject_on_psi_interval (J := 1300) (s := 23979 / 50000) (η := 81 / 100)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      (by
        rw [he]; exact hlog)
      ?_ ?_ nu2_anchor hn ho hc hu hg hL hU
  · intro t ht
    exact psi81_before3500 ht.1 (ht.2.trans_lt (by norm_num only))
  · intro r hr
    exact nu2_psi_gap_pos (by linarith only [hr.1]) (by linarith only [hr.2])

end PseudoPrime.PrimeTestBounds.MillerRabin
