/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiInterval
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu1PsiGap
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu1AnchorMiddle
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu1AnchorLow
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply2657
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Nonuniform witnesses on the NU1 interval -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, each odd nonuniform composite on [46.6, 90] has a
prime witness at coefficient 0.23. The finite ψ supply is below 2657. -/
public theorem nu1_witness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hu : ¬UniformKorseltTriple n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : (233 / 5 : ℝ) ≤ Real.log n) (hU : Real.log n ≤ (90 : ℝ)) :
    HasRejectingPrime n ((23 / 100 : ℝ) * Real.log n ^ 2) := by
  have hlog : Real.log ((215811 / 5000 : ℝ) ^ 2) ≤ 16 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck ((215811 / 5000) ^ 2) 11 32 0 16 = true by
            decide +kernel)).2
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h
  have he : (23979 / 50000 : ℝ) * (90) = 215811 / 5000 := by norm_num only
  apply
    exists_reject_on_psi_interval (J := 1850) (s := 23979 / 50000) (η := 81 / 100)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      (by
        rw [he]; exact hlog)
      ?_ ?_ (nu1_anchor_low.join nu1_anchor_middle le_rfl) hn ho hc hu hg hL hU
  · intro t ht
    exact psi81_before2657 ht.1 (ht.2.trans_lt (by norm_num only))
  · intro r hr
    exact nu1_psi_gap_pos (by linarith only [hr.1]) (by linarith only [hr.2])

end PseudoPrime.PrimeTestBounds.MillerRabin
