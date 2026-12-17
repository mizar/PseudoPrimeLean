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
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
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

/-! # Initial triple test for low row 12 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem free_score :
    meshDot (lowRow12.meshFree 3) = -24371787851788732392214932190479651953626617017 := by
  rw [ShortRow.mesh_free_coarse]
  decide +kernel

private theorem gain_1000 :
    directGain lowRow12 0 1000 = 4456933785331508087277660838990922078774124454 := by
  rw [direct_gain_small _ _ (by decide : 1000 ≤ 1000)]
  decide +kernel

private theorem gain_14983 :
    directGain lowRow12 1000 14983 = 12509899386806406776664696811418001134853589883 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1000)]
  decide +kernel

private theorem gain_17509 :
    directGain lowRow12 14983 17509 = 950690699314131930758787411512547360764156454 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14983)]
  decide +kernel

/-- Initial triple score for row 12. Add the gain for all covered
prime bases through 17509 to the uncovered mesh and subtract rounding costs. -/
theorem low_12_triple_17509 :
    directScore lowRow12 3 17509 = 47298307633976440776049117511492764911840813667 := by
  rw [direct_score_step _ _ (by decide : 14983 ≤ 17509), gain_17509]
  rw [direct_score_step _ _ (by decide : 1000 ≤ 14983), gain_14983]
  rw [direct_score_mesh, free_score, gain_1000]
  decide +kernel

private theorem adjustment :
    lowRow12.tailAdjust 3 = 1088926336217197546747144432968052072127438464 := by
  decide +kernel

/-- The gamma and integrated tail correction for row 12 at multiplier 3
is shared by every prime cutoff in this block. -/
theorem low_12_budget_3 (hrh : RiemannHypothesis) :
    RowBudget lowRow12 3 1088926336217197546747144432968052072127438464
      87453966316982610306688000000000000000000000 := by
  have hl : lowRow12.s * lowRow12.n = 1600 := by decide +kernel
  have hw : lowRow12.W = 27329364474057065720840 := by decide +kernel
  intro m D h
  apply low_row_12_valid.adjusted hl hrh (by decide)
  rw [adjustment, hw]
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
