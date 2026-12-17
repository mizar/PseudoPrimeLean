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

/-! # Initial triple test for low row 78 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem free_score :
    meshDot (lowRow78.meshFree 3) = -31785025401305644846284145498007920995583739718 := by
  rw [ShortRow.mesh_free_coarse]
  decide +kernel

private theorem gain_1000 :
    directGain lowRow78 0 1000 = 2441860062976802461684319910817929125542562157 := by
  rw [direct_gain_small _ _ (by decide : 1000 ≤ 1000)]
  decide +kernel

private theorem gain_14983 :
    directGain lowRow78 1000 14983 = 8872679868437470844055719355856801492494385025 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1000)]
  decide +kernel

private theorem gain_29989 :
    directGain lowRow78 14983 29989 = 5292833365628237939733535422603029058091611220 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14983)]
  decide +kernel

private theorem gain_44987 :
    directGain lowRow78 29989 44987 = 3679644837363071981837156308233564724522462439 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 29989)]
  decide +kernel

private theorem gain_59999 :
    directGain lowRow78 44987 59999 = 2707609513814733240517656906780194226007866196 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 44987)]
  decide +kernel

private theorem gain_74959 :
    directGain lowRow78 59999 74959 = 2055746328683610251620267763867279579648874730 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 59999)]
  decide +kernel

private theorem gain_85313 :
    directGain lowRow78 74959 85313 = 1163191912580998863753791737450501654013008374 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 74959)]
  decide +kernel

/-- Initial triple score for row 78. Add the gain for all covered
prime bases through 85313 to the uncovered mesh and subtract rounding costs. -/
theorem low_78_triple_85313 :
    directScore lowRow78 3 85313 = 73069238156604491006949585031762869092725386286 := by
  rw [direct_score_step _ _ (by decide : 74959 ≤ 85313), gain_85313]
  rw [direct_score_step _ _ (by decide : 59999 ≤ 74959), gain_74959]
  rw [direct_score_step _ _ (by decide : 44987 ≤ 59999), gain_59999]
  rw [direct_score_step _ _ (by decide : 29989 ≤ 44987), gain_44987]
  rw [direct_score_step _ _ (by decide : 14983 ≤ 29989), gain_29989]
  rw [direct_score_step _ _ (by decide : 1000 ≤ 14983), gain_14983]
  rw [direct_score_mesh, free_score, gain_1000]
  decide +kernel

private theorem adjustment :
    lowRow78.tailAdjust 3 = -2513825238499317366628402732319065760048916224 := by
  decide +kernel

/-- The gamma and integrated tail correction for row 78 at multiplier 3
is shared by every prime cutoff in this block. -/
theorem low_78_budget_3 (hrh : RiemannHypothesis) :
    RowBudget lowRow78 3 (-2513825238499317366628402732319065760048916224)
      60113109111739512427136000000000000000000000 := by
  have hl : lowRow78.s * lowRow78.n = 1600 := by decide +kernel
  have hw : lowRow78.W = 18785346597418597633480 := by decide +kernel
  intro m D h
  apply low_row_78_valid.adjusted hl hrh (by decide)
  rw [adjustment, hw]
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
