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

/-! # Initial triple test for low row 6 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem free_score :
    meshDot (lowRow6.meshFree 3) = -30650665582782954778785826757015728194148013767 := by
  rw [ShortRow.mesh_free_coarse]
  decide +kernel

private theorem gain_1000 :
    directGain lowRow6 0 1000 = 2480246934706685546642519800118322400773972018 := by
  rw [direct_gain_small _ _ (by decide : 1000 ≤ 1000)]
  decide +kernel

private theorem gain_14983 :
    directGain lowRow6 1000 14983 = 8972331736830197019467593969890775588029190342 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1000)]
  decide +kernel

private theorem gain_29989 :
    directGain lowRow6 14983 29989 = 5205189691727302369305124637532403801802257793 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14983)]
  decide +kernel

private theorem gain_44987 :
    directGain lowRow6 29989 44987 = 3539411929900477449970138276280029586122999363 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 29989)]
  decide +kernel

private theorem gain_59999 :
    directGain lowRow6 44987 59999 = 2555847764995764425204334384098450018565118182 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 44987)]
  decide +kernel

private theorem gain_74959 :
    directGain lowRow6 59999 74959 = 1908529765313905792161704259132369566273428352 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 59999)]
  decide +kernel

private theorem gain_77359 :
    directGain lowRow6 74959 77359 = 257889079185289520532588619597160512043256195 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 74959)]
  decide +kernel

/-- Initial triple score for row 6. Add the gain for all covered
prime bases through 77359 to the uncovered mesh and subtract rounding costs. -/
theorem low_6_triple_77359 :
    directScore lowRow6 3 77359 = 69027122027825999218261215544800360794428004813 := by
  rw [direct_score_step _ _ (by decide : 74959 ≤ 77359), gain_77359]
  rw [direct_score_step _ _ (by decide : 59999 ≤ 74959), gain_74959]
  rw [direct_score_step _ _ (by decide : 44987 ≤ 59999), gain_59999]
  rw [direct_score_step _ _ (by decide : 29989 ≤ 44987), gain_44987]
  rw [direct_score_step _ _ (by decide : 14983 ≤ 29989), gain_29989]
  rw [direct_score_step _ _ (by decide : 1000 ≤ 14983), gain_14983]
  rw [direct_score_mesh, free_score, gain_1000]
  decide +kernel

private theorem adjustment :
    lowRow6.tailAdjust 3 = -1787525605276093856109349372113373793366623232 := by
  decide +kernel

/-- The gamma and integrated tail correction for row 6 at multiplier 3
is shared by every prime cutoff in this block. -/
theorem low_6_budget_3 (hrh : RiemannHypothesis) :
    RowBudget lowRow6 3 (-1787525605276093856109349372113373793366623232)
      60048081862079804218240000000000000000000000 := by
  have hl : lowRow6.s * lowRow6.n = 1600 := by decide +kernel
  have hw : lowRow6.W = 18765025581899938818200 := by decide +kernel
  intro m D h
  apply low_row_6_valid.adjusted hl hrh (by decide)
  rw [adjustment, hw]
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
