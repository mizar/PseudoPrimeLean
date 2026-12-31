/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMeshMass
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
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

/-! # Signed prefix for the first low interval -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Worst uncovered trace for multiplier three on the first row, decoded
from the common direct mesh before the rounding allowance. -/
theorem low_zero_free_three :
    meshDot (lowRow0.meshFree 3) = -2344074494719420646781539349481154206067737287 := by
  rw [ShortRow.mesh_free_coarse]
  decide +kernel

/-- The same uncovered sum for the single-character comparison, evaluated
on precisely the same digits. -/
theorem low_zero_free_one :
    meshDot (lowRow0.meshFree 1) = -2343543236775424298989712858154985152009840653 := by
  rw [ShortRow.mesh_free_coarse]
  decide +kernel

/-- Gains at the first cutoff 96, including higher powers of every
covered prime. Both comparisons use this single value. -/
theorem low_zero_gain :
    directGain lowRow0 0 96 = 1567181888277975852041886109478337650901562633 := by
  rw [direct_gain_prefix]
  decide +kernel

/-- Both initial integer scores at log height 24.5. Use the common
gain, the two worst traces, and the kernel-checked rounding allowance. -/
theorem low_zero_scores :
    directScore lowRow0 3 96 = 3924653058351086787366075371260476107810298205 ∧
      directScore lowRow0 1 96 = 790820539766728747087416121744450053217212933 := by
  rw [direct_score_mesh, direct_score_mesh, low_zero_free_three, low_zero_free_one, low_zero_gain]
  decide +kernel

/-- Exact rational lower bounds for the two direct masses before charging
the gamma and integral terms in the first low comparison. -/
theorem low_zero_masses :
    3924653058351086787366075371260476107810298205 / 84164254207042553178624000000000000000000000 ≤
        directMass 3 96 lowRow0.test ∧
      790820539766728747087416121744450053217212933 / 84164254207042553178624000000000000000000000 ≤
        directMass 1 96 lowRow0.test := by
  have hn : 1210 ≤ lowRow0.s * lowRow0.n := by decide +kernel
  have hw : lowRow0.W = 26301329439700797868320 := by decide +kernel
  have h3 := low_row_0_valid.score_le_mass hn (by decide : 1 ≤ 3) 96
  have h1 := low_row_0_valid.score_le_mass hn (le_refl 1) 96
  rw [low_zero_scores.1, hw] at h3
  rw [low_zero_scores.2, hw] at h1
  norm_num only at h3 h1 ⊢
  exact ⟨h3, h1⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
