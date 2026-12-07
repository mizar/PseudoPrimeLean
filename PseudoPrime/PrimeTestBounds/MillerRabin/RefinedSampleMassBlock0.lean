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

/-- The candidate outward interval for the suffix starting at index 0. -/
private def sampleEdge0 : Analysis.IntegerInterval :=
  ⟨40030169571013607249714148986365615983982503830158237744643,
    40030169571013607249714148986365616142102120091431907413057⟩

/-- The candidate outward interval for the suffix starting at index 4096. -/
private def sampleEdge4096 : Analysis.IntegerInterval :=
  ⟨48892963833458302494134740685369368276603437899227563650908,
    48892963833458302494134740685369368449703639151315042139544⟩

/-- The candidate outward interval for the suffix starting at index 8192. -/
private def sampleEdge8192 : Analysis.IntegerInterval :=
  ⟨59717909202480898449439271726436341926815093597368136668414,
    59717909202480898449439271726436342113778476478459910878192⟩

/-- The candidate outward interval for the suffix starting at index 12288. -/
private def sampleEdge12288 : Analysis.IntegerInterval :=
  ⟨72938323031438123126232965510151927803015238513995906392422,
    72938323031438123126232965510151928001495436138328953857792⟩

/-- The candidate outward interval for the suffix starting at index 16384. -/
private def sampleEdge16384 : Analysis.IntegerInterval :=
  ⟨89059636039846990782340497959484004292788108834262196475204,
    89059636039846990782340497959484004498722558513559549214428⟩

/-- The candidate outward interval for the suffix starting at index 20480. -/
private def sampleEdge20480 : Analysis.IntegerInterval :=
  ⟨109025429608592517799861411874554847292085350917665143075051,
    109025429608592517799861411874554847499029379388891427750213⟩

/-- The candidate outward interval for the suffix starting at index 24576. -/
private def sampleEdge24576 : Analysis.IntegerInterval :=
  ⟨128885505250999348381441371788028251802353967754888223213089,
    128885505250999348381441371788028252001073189035055167869080⟩

/-- The candidate outward interval for the suffix starting at index 28672. -/
private def sampleEdge28672 : Analysis.IntegerInterval :=
  ⟨138333353203315526261912124557570445093356176536834008351011,
    138333353203315526261912124557570445275111727684679671390982⟩

/-- The candidate outward interval for the suffix starting at index 32768. -/
private def sampleEdge32768 : Analysis.IntegerInterval :=
  ⟨136533976712337156038408800651440014983918667145449905365308,
    136533976712337156038408800651440015143181878027037819621722⟩

/-- The candidate outward interval for the suffix starting at index 36864. -/
private def sampleEdge36864 : Analysis.IntegerInterval :=
  ⟨125302317514703669717437817388484247217383761682687297183051,
    125302317514703669717437817388484247352156762284375744934791⟩

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_0 :
    (let actual := refinedSamplePackedCheck 0 4096 sampleEdge4096
     (actual.lower, actual.upper)) =
      (sampleEdge0.lower, sampleEdge0.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_4096 :
    (let actual := refinedSamplePackedCheck 4096 4096 sampleEdge8192
     (actual.lower, actual.upper)) =
      (sampleEdge4096.lower, sampleEdge4096.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_8192 :
    (let actual := refinedSamplePackedCheck 8192 4096 sampleEdge12288
     (actual.lower, actual.upper)) =
      (sampleEdge8192.lower, sampleEdge8192.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_12288 :
    (let actual := refinedSamplePackedCheck 12288 4096 sampleEdge16384
     (actual.lower, actual.upper)) =
      (sampleEdge12288.lower, sampleEdge12288.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_16384 :
    (let actual := refinedSamplePackedCheck 16384 4096 sampleEdge20480
     (actual.lower, actual.upper)) =
      (sampleEdge16384.lower, sampleEdge16384.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_20480 :
    (let actual := refinedSamplePackedCheck 20480 4096 sampleEdge24576
     (actual.lower, actual.upper)) =
      (sampleEdge20480.lower, sampleEdge20480.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_24576 :
    (let actual := refinedSamplePackedCheck 24576 4096 sampleEdge28672
     (actual.lower, actual.upper)) =
      (sampleEdge24576.lower, sampleEdge24576.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_28672 :
    (let actual := refinedSamplePackedCheck 28672 4096 sampleEdge32768
     (actual.lower, actual.upper)) =
      (sampleEdge28672.lower, sampleEdge28672.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_32768 :
    (let actual := refinedSamplePackedCheck 32768 4096 sampleEdge36864
     (actual.lower, actual.upper)) =
      (sampleEdge32768.lower, sampleEdge32768.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
