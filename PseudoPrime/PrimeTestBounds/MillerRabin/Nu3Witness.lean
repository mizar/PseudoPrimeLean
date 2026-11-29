/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiInterval
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu3PsiGap
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu3Anchor
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply11539
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Nonuniform witnesses on the NU3 interval -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, an odd nonuniform composite on [120, 220] has a prime
witness at coefficient 0.235. The finite ψ input uses only the bands below 11539. -/
public theorem nu3_witness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hu : ¬UniformKorseltTriple n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : (120 : ℝ) ≤ Real.log n) (hU : Real.log n ≤ (220 : ℝ)) :
    HasRejectingPrime n ((47 / 200 : ℝ) * Real.log n ^ 2) := by
  have hlog : Real.log ((133309 / 1250 : ℝ) ^ 2) ≤ 16 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck ((133309 / 1250) ^ 2) 14 32 0 16 = true by
            decide +kernel)).2
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h
  have he : (12119 / 25000 : ℝ) * (220) = 133309 / 1250 := by norm_num only
  apply
    exists_reject_on_psi_interval (J := 1300) (s := 12119 / 25000) (η := 81 / 100)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      (by
        rw [he]; exact hlog)
      ?_ ?_ nu3_anchor hn ho hc hu hg hL hU
  · intro t ht
    exact psi81_before11539 ht.1 (ht.2.trans_lt (by norm_num only))
  · intro r hr
    exact nu3_psi_gap_pos (by linarith only [hr.1]) (by linarith only [hr.2])

end PseudoPrime.PrimeTestBounds.MillerRabin
