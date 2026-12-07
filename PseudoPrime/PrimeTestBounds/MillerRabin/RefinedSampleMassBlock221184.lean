/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMassPackedEval
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleMassCertificate
import all PseudoPrime.Analysis.IntegerIntervalComputed

/-! # Checked candidate endpoints for the factored spline mass -/

-- The numeric endpoints are internal inputs of the soundness proof.
set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The candidate outward interval for the suffix starting at index 221184. -/
private def sampleEdge221184 : Analysis.IntegerInterval :=
  ⟨16394669459173331368625771583666339821592686780965247828,
    16394669459173331368625771583666339838236155926784599902⟩

/-- The candidate outward interval for the suffix starting at index 225280. -/
private def sampleEdge225280 : Analysis.IntegerInterval :=
  ⟨13414265454257058267002854951332631261510726871718261362,
    13414265454257058267002854951332631275080860378138814265⟩

/-- The candidate outward interval for the suffix starting at index 229376. -/
private def sampleEdge229376 : Analysis.IntegerInterval :=
  ⟨10972223022834098827323820707963580788166599137485862626,
    10972223022834098827323820707963580799212294079779240294⟩

/-- The candidate outward interval for the suffix starting at index 233472. -/
private def sampleEdge233472 : Analysis.IntegerInterval :=
  ⟨8970534428467471908754251014224348550720360257951040060,
    8970534428467471908754251014224348559690146724812592858⟩

/-- The candidate outward interval for the suffix starting at index 237568. -/
private def sampleEdge237568 : Analysis.IntegerInterval :=
  ⟨7328864878593638071082400834905415940749763810288680776,
    7328864878593638071082400834905415948010015791527789926⟩

/-- The candidate outward interval for the suffix starting at index 241664. -/
private def sampleEdge241664 : Analysis.IntegerInterval :=
  ⟨5981328409125234430202623802128669581391317728964502417,
    5981328409125234430202623802128669587241213241653888748⟩

/-- The candidate outward interval for the suffix starting at index 245760. -/
private def sampleEdge245760 : Analysis.IntegerInterval :=
  ⟨4873843650608299094750291478587395399857632523723384396,
    4873843650608299094750291478587395404541473662230488637⟩

/-- The candidate outward interval for the suffix starting at index 249856. -/
private def sampleEdge249856 : Analysis.IntegerInterval :=
  ⟨3961963351061998540274547401219184560344658133205715399,
    3961963351061998540274547401219184564062058051514892306⟩

/-- The candidate outward interval for the suffix starting at index 253952. -/
private def sampleEdge253952 : Analysis.IntegerInterval :=
  ⟨3209090553236354060775595498943960802302077930891121977,
    3209090553236354060775595498943960805216438938919240072⟩

/-- The candidate outward interval for the suffix starting at index 258048. -/
private def sampleEdge258048 : Analysis.IntegerInterval :=
  ⟨2585009826611158835277573792071097633477789978428231530,
    2585009826611158835277573792071097635723431747753192447⟩

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_221184 :
    (let actual := refinedSamplePackedCheck 221184 4096 sampleEdge225280
     (actual.lower, actual.upper)) =
      (sampleEdge221184.lower, sampleEdge221184.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_225280 :
    (let actual := refinedSamplePackedCheck 225280 4096 sampleEdge229376
     (actual.lower, actual.upper)) =
      (sampleEdge225280.lower, sampleEdge225280.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_229376 :
    (let actual := refinedSamplePackedCheck 229376 4096 sampleEdge233472
     (actual.lower, actual.upper)) =
      (sampleEdge229376.lower, sampleEdge229376.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_233472 :
    (let actual := refinedSamplePackedCheck 233472 4096 sampleEdge237568
     (actual.lower, actual.upper)) =
      (sampleEdge233472.lower, sampleEdge233472.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_237568 :
    (let actual := refinedSamplePackedCheck 237568 4096 sampleEdge241664
     (actual.lower, actual.upper)) =
      (sampleEdge237568.lower, sampleEdge237568.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_241664 :
    (let actual := refinedSamplePackedCheck 241664 4096 sampleEdge245760
     (actual.lower, actual.upper)) =
      (sampleEdge241664.lower, sampleEdge241664.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_245760 :
    (let actual := refinedSamplePackedCheck 245760 4096 sampleEdge249856
     (actual.lower, actual.upper)) =
      (sampleEdge245760.lower, sampleEdge245760.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_249856 :
    (let actual := refinedSamplePackedCheck 249856 4096 sampleEdge253952
     (actual.lower, actual.upper)) =
      (sampleEdge249856.lower, sampleEdge249856.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_253952 :
    (let actual := refinedSamplePackedCheck 253952 4096 sampleEdge258048
     (actual.lower, actual.upper)) =
      (sampleEdge253952.lower, sampleEdge253952.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
