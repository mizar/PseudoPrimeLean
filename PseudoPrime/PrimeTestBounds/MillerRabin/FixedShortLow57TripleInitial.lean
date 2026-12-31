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

/-! # Initial triple test for low row 57 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem free_score :
    meshDot (lowRow57.meshFree 3) = -17577876837085394974431715804312310383175090771 := by
  rw [ShortRow.mesh_free_coarse]
  decide +kernel

/-- Initial triple score for row 57. Add the gain for all covered
prime bases through 6737 to the uncovered mesh and subtract rounding costs. -/
theorem low_57_triple_6737 :
    directScore lowRow57 3 6737 = 33443558487690917788970517770516906442251270281 := by
  have h : directGain lowRow57 0 6737 = 12755358831206054251908485608437946273020845943 := by
    rw [direct_gain_prefix]
    decide +kernel
  rw [direct_score_mesh, free_score, h]
  decide +kernel

private theorem adjustment :
    lowRow57.tailAdjust 3 = 1245993425539044041059491791084213080055200000 := by decide +kernel

/-- The gamma and integrated tail correction for row 57 at multiplier 3
is shared by every prime cutoff in this block. -/
theorem low_57_budget_3 (hrh : RiemannHypothesis) :
    RowBudget lowRow57 3 1245993425539044041059491791084213080055200000
      97396548446298440186432000000000000000000000 := by
  have hl : lowRow57.s * lowRow57.n = 1600 := by decide +kernel
  have hw : lowRow57.W = 30436421389468262558260 := by decide +kernel
  intro m D h
  apply low_row_57_valid.adjusted hl hrh (by decide)
  rw [adjustment, hw]
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
