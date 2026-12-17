/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailAdjust
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSmallGain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMeshMass
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow78
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow78
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMesh
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights01
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights02
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights03
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights04
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights05
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights06
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights07
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights08
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights09
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights10
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights11
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights13
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights14
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights15
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights16
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights17
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights18
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights19
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights20
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights21
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights22
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights23
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEnumeration
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.JointPackedMask
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Initial triple test for low row 85 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem free_score :
    meshDot (lowRow85.meshFree 3) = -30444577947825764515297085475352255956890185567 := by
  rw [ShortRow.mesh_free_coarse]
  decide +kernel

private theorem gain_1000 :
    directGain lowRow85 0 1000 = 2567547973436638756245779660137756928952740724 := by
  rw [direct_gain_small _ _ (by decide : 1000 ≤ 1000)]
  decide +kernel

private theorem gain_14983 :
    directGain lowRow85 1000 14983 = 9245323980160973397330661436768381479345292842 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1000)]
  decide +kernel

private theorem gain_29989 :
    directGain lowRow85 14983 29989 = 5241760668295777014758201403482606350898126022 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14983)]
  decide +kernel

private theorem gain_44987 :
    directGain lowRow85 29989 44987 = 3500743678529760930887934391184839243914075910 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 29989)]
  decide +kernel

private theorem gain_59999 :
    directGain lowRow85 44987 59999 = 2489764431246850357040929485020372381577932184 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 44987)]
  decide +kernel

private theorem gain_72053 :
    directGain lowRow85 59999 72053 = 1513200486504309492454726037709391408822414080 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 59999)]
  decide +kernel

/-- Initial triple score for row 85. Add the gain for all covered
prime bases through 72053 to the uncovered mesh and subtract rounding costs. -/
theorem low_85_triple_72053 :
    directScore lowRow85 3 72053 = 67788786924841294935449957633492923083571107241 := by
  rw [direct_score_step _ _ (by decide : 59999 ≤ 72053), gain_72053]
  rw [direct_score_step _ _ (by decide : 44987 ≤ 59999), gain_59999]
  rw [direct_score_step _ _ (by decide : 29989 ≤ 44987), gain_44987]
  rw [direct_score_step _ _ (by decide : 14983 ≤ 29989), gain_29989]
  rw [direct_score_step _ _ (by decide : 1000 ≤ 14983), gain_14983]
  rw [direct_score_mesh, free_score, gain_1000]
  decide +kernel

private theorem adjustment :
    lowRow85.tailAdjust 3 = -1353932580044869158209273927311620621940332160 := by
  decide +kernel

/-- The gamma and integrated tail correction for row 85 at multiplier 3
is shared by every prime cutoff in this block. -/
theorem low_85_budget_3 (hrh : RiemannHypothesis) :
    RowBudget lowRow85 3 (-1353932580044869158209273927311620621940332160)
      61361188260583693678144000000000000000000000 := by
  have hl : lowRow85.s * lowRow85.n = 1600 := by decide +kernel
  have hw : lowRow85.W = 19175371331432404274420 := by decide +kernel
  intro m D h
  apply low_row_85_valid.adjusted hl hrh (by decide)
  rw [adjustment, hw]
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
