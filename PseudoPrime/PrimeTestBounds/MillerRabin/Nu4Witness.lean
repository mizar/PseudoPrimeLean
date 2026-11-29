/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiInterval
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu4PsiGap
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu4Anchor
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply31539
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Nonuniform witnesses on the NU4 interval -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, an odd nonuniform composite on [220, 342] has a prime
witness at coefficient 0.24. The finite ψ input uses only the bands below 31539. -/
public theorem nu4_witness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hu : ¬UniformKorseltTriple n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : (220 : ℝ) ≤ Real.log n) (hU : Real.log n ≤ (342 : ℝ)) :
    HasRejectingPrime n ((6 / 25 : ℝ) * Real.log n ^ 2) := by
  have hlog : Real.log ((8377119 / 50000 : ℝ) ^ 2) ≤ 16 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck ((8377119 / 50000) ^ 2) 15 32 0 16 = true by
            decide +kernel)).2
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h
  have he : (48989 / 100000 : ℝ) * (342) = 8377119 / 50000 := by norm_num only
  apply
    exists_reject_on_psi_interval (J := 2500) (s := 48989 / 100000) (η := 81 / 100)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      (by
        rw [he]; exact hlog)
      ?_ ?_ nu4_anchor hn ho hc hu hg hL hU
  · intro t ht
    exact psi81_before31539 ht.1 (ht.2.trans_lt (by norm_num only))
  · intro r hr
    exact nu4_psi_gap_pos (by linarith only [hr.1]) (by linarith only [hr.2])

end PseudoPrime.PrimeTestBounds.MillerRabin
