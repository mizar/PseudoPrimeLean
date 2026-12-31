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
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPrefixGain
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

/-! # Initial single test for low row 85 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem free_score :
    meshDot (lowRow85.meshFree 1) = -30444577947825764515297085475352255956890185567 := by
  rw [ShortRow.mesh_free_coarse]
  decide +kernel

private theorem gain_14983 :
    directGain lowRow85 0 14983 = 11812871953597612153576441096906138408298033566 := by
  rw [direct_gain_prefix]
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

private theorem gain_74959 :
    directGain lowRow85 59999 74959 = 1834565748243827370217076532567050915588749468 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 59999)]
  decide +kernel

private theorem gain_89989 :
    directGain lowRow85 74959 89989 = 1415185643359388186637056213783595902110991564 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 74959)]
  decide +kernel

private theorem gain_90379 :
    directGain lowRow85 89989 90379 = 36007325229094209036377330681237215207260229 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 89989)]
  decide +kernel

/-- Initial single score for row 85. Add the gain for all covered
prime bases through 90379 to the uncovered mesh and subtract rounding costs. -/
theorem low_85_single_90379 :
    directScore lowRow85 1 90379 = 22217220949168795814302318582443354167106474239 := by
  rw [direct_score_step _ _ (by decide : 89989 ≤ 90379), gain_90379]
  rw [direct_score_step _ _ (by decide : 74959 ≤ 89989), gain_89989]
  rw [direct_score_step _ _ (by decide : 59999 ≤ 74959), gain_74959]
  rw [direct_score_step _ _ (by decide : 44987 ≤ 59999), gain_59999]
  rw [direct_score_step _ _ (by decide : 29989 ≤ 44987), gain_44987]
  rw [direct_score_step _ _ (by decide : 14983 ≤ 29989), gain_29989]
  rw [direct_score_mesh, free_score, gain_14983]
  decide +kernel

private theorem adjustment :
    lowRow85.tailAdjust 1 = -1850603459324298818986677595998222518391897472 := by decide +kernel

/-- The gamma and integrated tail correction for row 85 at multiplier 1
is shared by every prime cutoff in this block. -/
theorem low_85_budget_1 (hrh : RiemannHypothesis) :
    RowBudget lowRow85 1 (-1850603459324298818986677595998222518391897472)
      61361188260583693678144000000000000000000000 := by
  have hl : lowRow85.s * lowRow85.n = 1600 := by decide +kernel
  have hw : lowRow85.W = 19175371331432404274420 := by decide +kernel
  intro m D h
  apply low_row_85_valid.adjusted hl hrh (by decide)
  rw [adjustment, hw]
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
