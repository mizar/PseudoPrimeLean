/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandGain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPages
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandTrack34
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandThreshold
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34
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

/-! # Signed direct bounds on row 34 with the minus correction -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem free :
    meshDot (bandFree (lowRow34.bandKnots bandSamples34 (-1))) =
      -9202243656603283145324307746115659876202560159840638 := by
  rw [mesh_band_free]
  decide +kernel

private theorem gain1401 :
    bandGain (lowRow34.bandKnots bandSamples34 (-1)) 1401 =
      6789080520919687276624193968779718210233993853570324 := by
  rw [band_gain_small _ 1401]
  decide +kernel

private theorem gain1409 :
    bandGain (lowRow34.bandKnots bandSamples34 (-1)) 1409 =
      6799052728416828026853879416977079019014594378266288 := by
  rw [band_gain_small _ 1409]
  decide +kernel

private theorem gain1423 :
    bandGain (lowRow34.bandKnots bandSamples34 (-1)) 1423 =
      6808920115045558674813949299625470421016397175734612 := by
  rw [band_gain_small _ 1423]
  decide +kernel

/-- The checked signed scores exceed all required masses throughout
the root interval, after paying the common interpolation budget. -/
theorem band_minus_34 {a : ℝ} (ha : a ∈ Set.Icc (bandLeft34 : ℝ) (bandRight34 : ℝ)) :
    1906379 / 10000 ≤ bandMass lowRow34 a (-1) 1401 ∧
      1912622 / 10000 ≤ bandMass lowRow34 a (-1) 1409 ∧
      1914399 / 10000 ≤ bandMass lowRow34 a (-1) 1423 := by
  have hl : 0 < bandLeft34 := by decide +kernel
  have hp : 0 < a := lt_of_lt_of_le (by exact_mod_cast hl) ha.1
  have ht :=
    (band_track_34 ha).approx low_row_34_valid (by decide +kernel) hp (s := (-1)) (by norm_num only)
  refine ⟨?_, ?_, ?_⟩
  · have h :=
      ht.mass 1401 (P := 1906379 / 10000)
        (by
          rw [band_raw_eq, free, gain1401]
          norm_num only [lowRow34])
    simpa only [Int.cast_neg, Int.cast_one, Nat.cast_ofNat] using! h
  · have h :=
      ht.mass 1409 (P := 1912622 / 10000)
        (by
          rw [band_raw_eq, free, gain1409]
          norm_num only [lowRow34])
    simpa only [Int.cast_neg, Int.cast_one, Nat.cast_ofNat] using! h
  · have h :=
      ht.mass 1423 (P := 1914399 / 10000)
        (by
          rw [band_raw_eq, free, gain1423]
          norm_num only [lowRow34])
    simpa only [Int.cast_neg, Int.cast_one, Nat.cast_ofNat] using! h

end PseudoPrime.PrimeTestBounds.MillerRabin
