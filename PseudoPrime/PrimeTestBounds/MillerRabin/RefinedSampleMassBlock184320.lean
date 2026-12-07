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

/-- The candidate outward interval for the suffix starting at index 184320. -/
private def sampleEdge184320 : Analysis.IntegerInterval :=
  ⟨99306981388157895146365840162327574950119928382739035183,
    99306981388157895146365840162327575051773416875081088037⟩

/-- The candidate outward interval for the suffix starting at index 188416. -/
private def sampleEdge188416 : Analysis.IntegerInterval :=
  ⟨81304265585152954873081224089321153041246896019298762971,
    81304265585152954873081224089321153124459199494424580682⟩

/-- The candidate outward interval for the suffix starting at index 192512. -/
private def sampleEdge192512 : Analysis.IntegerInterval :=
  ⟨66564575440465869845598811008319051554887602340795126623,
    66564575440465869845598811008319051622999030191031932448⟩

/-- The candidate outward interval for the suffix starting at index 196608. -/
private def sampleEdge196608 : Analysis.IntegerInterval :=
  ⟨54496355433601973578847467666174309863618774377903395878,
    54496355433601973578847467666174309919363741470513374134⟩

/-- The candidate outward interval for the suffix starting at index 200704. -/
private def sampleEdge200704 : Analysis.IntegerInterval :=
  ⟨44615265520347854103804454057427572093150091959336703035,
    44615265520347854103804454057427572138766894986062521753⟩

/-- The candidate outward interval for the suffix starting at index 204800. -/
private def sampleEdge204800 : Analysis.IntegerInterval :=
  ⟨36524742868167869423048772259008330644798537334557025614,
    36524742868167869423048772259008330682119227875355243186⟩

/-- The candidate outward interval for the suffix starting at index 208896. -/
private def sampleEdge208896 : Analysis.IntegerInterval :=
  ⟨29900086394449732491652905864212348438567509800918009595,
    29900086394449732491652905864212348469091472722813351585⟩

/-- The candidate outward interval for the suffix starting at index 212992. -/
private def sampleEdge212992 : Analysis.IntegerInterval :=
  ⟨24475425375514374314506518177652156912155369006069545072,
    24475425375514374314506518177652156937109561233109850904⟩

/-- The candidate outward interval for the suffix starting at index 217088. -/
private def sampleEdge217088 : Analysis.IntegerInterval :=
  ⟨20033049115754365313794124054762827614370143395096742217,
    20033049115754365313794124054762827634758413179231901118⟩

/-- The candidate outward interval for the suffix starting at index 221184. -/
private def sampleEdge221184 : Analysis.IntegerInterval :=
  ⟨16394669459173331368625771583666339821592686780965247828,
    16394669459173331368625771583666339838236155926784599902⟩

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_184320 :
    (let actual := refinedSamplePackedCheck 184320 4096 sampleEdge188416
     (actual.lower, actual.upper)) =
      (sampleEdge184320.lower, sampleEdge184320.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_188416 :
    (let actual := refinedSamplePackedCheck 188416 4096 sampleEdge192512
     (actual.lower, actual.upper)) =
      (sampleEdge188416.lower, sampleEdge188416.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_192512 :
    (let actual := refinedSamplePackedCheck 192512 4096 sampleEdge196608
     (actual.lower, actual.upper)) =
      (sampleEdge192512.lower, sampleEdge192512.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_196608 :
    (let actual := refinedSamplePackedCheck 196608 4096 sampleEdge200704
     (actual.lower, actual.upper)) =
      (sampleEdge196608.lower, sampleEdge196608.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_200704 :
    (let actual := refinedSamplePackedCheck 200704 4096 sampleEdge204800
     (actual.lower, actual.upper)) =
      (sampleEdge200704.lower, sampleEdge200704.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_204800 :
    (let actual := refinedSamplePackedCheck 204800 4096 sampleEdge208896
     (actual.lower, actual.upper)) =
      (sampleEdge204800.lower, sampleEdge204800.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_208896 :
    (let actual := refinedSamplePackedCheck 208896 4096 sampleEdge212992
     (actual.lower, actual.upper)) =
      (sampleEdge208896.lower, sampleEdge208896.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_212992 :
    (let actual := refinedSamplePackedCheck 212992 4096 sampleEdge217088
     (actual.lower, actual.upper)) =
      (sampleEdge212992.lower, sampleEdge212992.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_217088 :
    (let actual := refinedSamplePackedCheck 217088 4096 sampleEdge221184
     (actual.lower, actual.upper)) =
      (sampleEdge217088.lower, sampleEdge217088.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
