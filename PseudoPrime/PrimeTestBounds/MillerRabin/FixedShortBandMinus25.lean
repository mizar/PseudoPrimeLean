/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandGain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPages
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandTrack25
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandThreshold
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPages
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

/-! # Signed direct bounds on row 25 with the minus correction -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem free :
    meshDot (bandFree (lowRow25.bandKnots bandSamples25 (-1))) =
      -7191604607158806364221710743186878611871452904546880 := by
  rw [mesh_band_free]
  decide +kernel

private theorem gain800 :
    bandGain (lowRow25.bandKnots bandSamples25 (-1)) 800 =
      5251227673005530548015874576439287005637889479160656 := by
  rw [band_gain_small _ 800]
  decide +kernel

private theorem gain811 :
    bandGain (lowRow25.bandKnots bandSamples25 (-1)) 811 =
      5275707256595341973985111933368074717082990845907440 := by
  rw [band_gain_small _ 811]
  decide +kernel

/-- The checked signed scores exceed all required masses throughout
the root interval, after paying the common interpolation budget. -/
theorem band_minus_25 {a : ℝ} (ha : a ∈ Set.Icc (bandLeft25 : ℝ) (bandRight25 : ℝ)) :
    1545701 / 10000 ≤ bandMass lowRow25 a (-1) 800 ∧
      1553086 / 10000 ≤ bandMass lowRow25 a (-1) 811 := by
  have hl : 0 < bandLeft25 := by decide +kernel
  have hp : 0 < a := lt_of_lt_of_le (by exact_mod_cast hl) ha.1
  have ht :=
    (band_track_25 ha).approx low_row_25_valid (by decide +kernel) hp (s := (-1)) (by norm_num only)
  refine ⟨?_, ?_⟩
  · have h :=
      ht.mass 800 (P := 1545701 / 10000)
        (by
          rw [band_raw_eq, free, gain800]
          norm_num only [lowRow25])
    simpa only [Int.cast_neg, Int.cast_one, Nat.cast_ofNat] using! h
  · have h :=
      ht.mass 811 (P := 1553086 / 10000)
        (by
          rw [band_raw_eq, free, gain811]
          norm_num only [lowRow25])
    simpa only [Int.cast_neg, Int.cast_one, Nat.cast_ofNat] using! h

end PseudoPrime.PrimeTestBounds.MillerRabin
