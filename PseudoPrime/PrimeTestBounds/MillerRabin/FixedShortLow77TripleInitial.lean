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
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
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

/-! # Initial triple test for low row 77 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem free_score :
    meshDot (lowRow77.meshFree 3) = -29337022385158253928202173027406989485053596758 := by
  rw [ShortRow.mesh_free_coarse]
  decide +kernel

private theorem gain_1000 :
    directGain lowRow77 0 1000 = 2543020045654677568076539318112023192818254890 := by
  rw [direct_gain_small _ _ (by decide : 1000 ≤ 1000)]
  decide +kernel

private theorem gain_14983 :
    directGain lowRow77 1000 14983 = 9124851478518307496967316182989567749605441520 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1000)]
  decide +kernel

private theorem gain_29989 :
    directGain lowRow77 14983 29989 = 5093235720676081930479770584629899020974470647 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 14983)]
  decide +kernel

private theorem gain_44987 :
    directGain lowRow77 29989 44987 = 3360462090448350950462767669065288586038273625 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 29989)]
  decide +kernel

private theorem gain_59999 :
    directGain lowRow77 44987 59999 = 2365581644618684353063379278191954282228909097 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 44987)]
  decide +kernel

private theorem gain_65617 :
    directGain lowRow77 59999 65617 = 697204007863985174766255912562719421506521602 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 59999)]
  decide +kernel

/-- Initial triple score for row 77. Add the gain for all covered
prime bases through 65617 to the uncovered mesh and subtract rounding costs. -/
theorem low_77_triple_65617 :
    directScore lowRow77 3 65617 = 63400397565932451739610389558917824671857765886 := by
  rw [direct_score_step _ _ (by decide : 59999 ≤ 65617), gain_65617]
  rw [direct_score_step _ _ (by decide : 44987 ≤ 59999), gain_59999]
  rw [direct_score_step _ _ (by decide : 29989 ≤ 44987), gain_44987]
  rw [direct_score_step _ _ (by decide : 14983 ≤ 29989), gain_29989]
  rw [direct_score_step _ _ (by decide : 1000 ≤ 14983), gain_14983]
  rw [direct_score_mesh, free_score, gain_1000]
  decide +kernel

private theorem adjustment :
    lowRow77.tailAdjust 3 = -1063939153644606869444562089334664510684956800 := by
  decide +kernel

/-- The gamma and integrated tail correction for row 77 at multiplier 3
is shared by every prime cutoff in this block. -/
theorem low_77_budget_3 (hrh : RiemannHypothesis) :
    RowBudget lowRow77 3 (-1063939153644606869444562089334664510684956800)
      60271182260446989244928000000000000000000000 := by
  have hl : lowRow77.s * lowRow77.n = 1600 := by decide +kernel
  have hw : lowRow77.W = 18834744456389684139040 := by decide +kernel
  intro m D h
  apply low_row_77_valid.adjusted hl hrh (by decide)
  rw [adjustment, hw]
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
