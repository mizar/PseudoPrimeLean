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

/-- The candidate outward interval for the suffix starting at index 110592. -/
private def sampleEdge110592 : Analysis.IntegerInterval :=
  ⟨3634588616074597360448219070390829279276070383621801468013,
    3634588616074597360448219070390829282997887409988839333010⟩

/-- The candidate outward interval for the suffix starting at index 114688. -/
private def sampleEdge114688 : Analysis.IntegerInterval :=
  ⟨2975749436010050748588350928335024068113775489043550139074,
    2975749436010050748588350928335024071160940863740819697921⟩

/-- The candidate outward interval for the suffix starting at index 118784. -/
private def sampleEdge118784 : Analysis.IntegerInterval :=
  ⟨2436337529426715000654270682914345829124797467909686754333,
    2436337529426715000654270682914345831619604656127141431346⟩

/-- The candidate outward interval for the suffix starting at index 122880. -/
private def sampleEdge122880 : Analysis.IntegerInterval :=
  ⟨1994704402499849301969954611066127399368686943211268479691,
    1994704402499849301969954611066127401411261340924894103430⟩

/-- The candidate outward interval for the suffix starting at index 126976. -/
private def sampleEdge126976 : Analysis.IntegerInterval :=
  ⟨1633125767159396459105995730315052727302221515348825176122,
    1633125767159396459105995730315052728974538833974913763029⟩

/-- The candidate outward interval for the suffix starting at index 131072. -/
private def sampleEdge131072 : Analysis.IntegerInterval :=
  ⟨1337090203174178376276716161871626257293710411826633691132,
    1337090203174178376276716161871626258662886652515966655138⟩

/-- The candidate outward interval for the suffix starting at index 135168. -/
private def sampleEdge135168 : Analysis.IntegerInterval :=
  ⟨1094716763905843245695355491133273237042022507295309691672,
    1094716763905843245695355491133273238163007563134354521703⟩

/-- The candidate outward interval for the suffix starting at index 139264. -/
private def sampleEdge139264 : Analysis.IntegerInterval :=
  ⟨896278152201382770120399716707250107923657718731423001377,
    896278152201382770120399716707250108841440708621521775082⟩

/-- The candidate outward interval for the suffix starting at index 143360. -/
private def sampleEdge143360 : Analysis.IntegerInterval :=
  ⟨733810329805244076536654793846863988696559530498440757201,
    733810329805244076536654793846863989447974372574467059250⟩

/-- The candidate outward interval for the suffix starting at index 147456. -/
private def sampleEdge147456 : Analysis.IntegerInterval :=
  ⟨600792892539422774484226804572327854864023804784897900006,
    600792892539422774484226804572327855479227493458799109141⟩

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_110592 :
    (let actual := refinedSamplePackedCheck 110592 4096 sampleEdge114688
     (actual.lower, actual.upper)) =
      (sampleEdge110592.lower, sampleEdge110592.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_114688 :
    (let actual := refinedSamplePackedCheck 114688 4096 sampleEdge118784
     (actual.lower, actual.upper)) =
      (sampleEdge114688.lower, sampleEdge114688.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_118784 :
    (let actual := refinedSamplePackedCheck 118784 4096 sampleEdge122880
     (actual.lower, actual.upper)) =
      (sampleEdge118784.lower, sampleEdge118784.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_122880 :
    (let actual := refinedSamplePackedCheck 122880 4096 sampleEdge126976
     (actual.lower, actual.upper)) =
      (sampleEdge122880.lower, sampleEdge122880.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_126976 :
    (let actual := refinedSamplePackedCheck 126976 4096 sampleEdge131072
     (actual.lower, actual.upper)) =
      (sampleEdge126976.lower, sampleEdge126976.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_131072 :
    (let actual := refinedSamplePackedCheck 131072 4096 sampleEdge135168
     (actual.lower, actual.upper)) =
      (sampleEdge131072.lower, sampleEdge131072.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_135168 :
    (let actual := refinedSamplePackedCheck 135168 4096 sampleEdge139264
     (actual.lower, actual.upper)) =
      (sampleEdge135168.lower, sampleEdge135168.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_139264 :
    (let actual := refinedSamplePackedCheck 139264 4096 sampleEdge143360
     (actual.lower, actual.upper)) =
      (sampleEdge139264.lower, sampleEdge139264.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_143360 :
    (let actual := refinedSamplePackedCheck 143360 4096 sampleEdge147456
     (actual.lower, actual.upper)) =
      (sampleEdge143360.lower, sampleEdge143360.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
