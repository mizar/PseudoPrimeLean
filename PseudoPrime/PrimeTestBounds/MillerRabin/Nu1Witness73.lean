/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiInterval
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu1PsiGap
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu1AnchorLow
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu1AnchorEighth
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupplyLow
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Restricted NU1 witness through log 73 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, the NU1 gap and its first eight anchors give coefficient
0.23 through log 73, using the low and middle ψ segments only. -/
public theorem nu1_witness_to_73 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hu : ¬UniformKorseltTriple n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : (233 / 5 : ℝ) ≤ Real.log n) (hU : Real.log n ≤ (73 : ℝ)) :
    HasRejectingPrime n ((23 / 100 : ℝ) * Real.log n ^ 2) := by
  have hlog : Real.log ((1750467 / 50000 : ℝ) ^ 2) ≤ 16 := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck ((1750467 / 50000) ^ 2) 11 32 0 16 = true by
            decide +kernel)).2
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h
  have he : (23979 / 50000 : ℝ) * 73 = 1750467 / 50000 := by norm_num only
  have hanchor : IndexAnchorOn 1850 (23979 / 50000) (233 / 5) 73 :=
    (nu1_anchor_low.join nu1_anchor_eighth le_rfl).restrict le_rfl (by norm_num only)
  apply
    exists_reject_on_psi_interval (J := 1850) (s := 23979 / 50000) (η := 81 / 100)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      (by
        rw [he]; exact hlog)
      ?_ ?_ hanchor hn ho hc hu hg hL hU
  · intro t ht
    exact psi81_before1423 ht.1 (ht.2.trans_lt (by norm_num only))
  · intro r hr
    exact nu1_psi_gap_pos (by linarith only [hr.1]) (by linarith only [hr.2])

end PseudoPrime.PrimeTestBounds.MillerRabin
