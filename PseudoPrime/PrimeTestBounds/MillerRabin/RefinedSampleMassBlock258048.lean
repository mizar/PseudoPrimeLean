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

/-- The candidate outward interval for the suffix starting at index 258048. -/
private def sampleEdge258048 : Analysis.IntegerInterval :=
  ⟨2585009826611158835277573792071097633477789978428231530,
    2585009826611158835277573792071097635723431747753192447⟩

/-- The candidate outward interval for the suffix starting at index 262144. -/
private def sampleEdge262144 : Analysis.IntegerInterval :=
  ⟨2064674620584576024211967795316218253040642413017006089,
    2064674620584576024211967795316218254728889259641876681⟩

/-- The candidate outward interval for the suffix starting at index 266240. -/
private def sampleEdge266240 : Analysis.IntegerInterval :=
  ⟨1627202056076642837413879330105748656421053736203552119,
    1627202056076642837413879330105748657645553239692061942⟩

/-- The candidate outward interval for the suffix starting at index 270336. -/
private def sampleEdge270336 : Analysis.IntegerInterval :=
  ⟨1255034823398840076013089119073069626962810927102241885,
    1255034823398840076013089119073069627804331485966127536⟩

/-- The candidate outward interval for the suffix starting at index 274432. -/
private def sampleEdge274432 : Analysis.IntegerInterval :=
  ⟨933236544986130499938487408616569702594032627794964124,
    933236544986130499938487408616569703124974198224943402⟩

/-- The candidate outward interval for the suffix starting at index 278528. -/
private def sampleEdge278528 : Analysis.IntegerInterval :=
  ⟨648892324530015488916970775659961789090479378960412455,
    648892324530015488916970775659961789379329368205305550⟩

/-- The candidate outward interval for the suffix starting at index 282624. -/
private def sampleEdge282624 : Analysis.IntegerInterval :=
  ⟨390590432271032854648051949116652741478144277053370581,
    390590432271032854648051949116652741594119636511776582⟩

/-- The candidate outward interval for the suffix starting at index 286720. -/
private def sampleEdge286720 : Analysis.IntegerInterval :=
  ⟨147964305061832427018663183930028250380143908132546602,
    147964305061832427018663183930028250398281721434089203⟩

/-- The candidate outward interval for the suffix starting at index 289279. -/
private def sampleEdge289279 : Analysis.IntegerInterval :=
  ⟨0,
    0⟩

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_258048 :
    (let actual := refinedSamplePackedCheck 258048 4096 sampleEdge262144
     (actual.lower, actual.upper)) =
      (sampleEdge258048.lower, sampleEdge258048.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_262144 :
    (let actual := refinedSamplePackedCheck 262144 4096 sampleEdge266240
     (actual.lower, actual.upper)) =
      (sampleEdge262144.lower, sampleEdge262144.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_266240 :
    (let actual := refinedSamplePackedCheck 266240 4096 sampleEdge270336
     (actual.lower, actual.upper)) =
      (sampleEdge266240.lower, sampleEdge266240.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_270336 :
    (let actual := refinedSamplePackedCheck 270336 4096 sampleEdge274432
     (actual.lower, actual.upper)) =
      (sampleEdge270336.lower, sampleEdge270336.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_274432 :
    (let actual := refinedSamplePackedCheck 274432 4096 sampleEdge278528
     (actual.lower, actual.upper)) =
      (sampleEdge274432.lower, sampleEdge274432.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_278528 :
    (let actual := refinedSamplePackedCheck 278528 4096 sampleEdge282624
     (actual.lower, actual.upper)) =
      (sampleEdge278528.lower, sampleEdge278528.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_282624 :
    (let actual := refinedSamplePackedCheck 282624 4096 sampleEdge286720
     (actual.lower, actual.upper)) =
      (sampleEdge282624.lower, sampleEdge282624.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_286720 :
    (let actual := refinedSamplePackedCheck 286720 2559 sampleEdge289279
     (actual.lower, actual.upper)) =
      (sampleEdge286720.lower, sampleEdge286720.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
