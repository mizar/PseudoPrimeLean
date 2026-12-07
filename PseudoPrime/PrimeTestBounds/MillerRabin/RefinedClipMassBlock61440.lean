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
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedClipMassCertificate
import all PseudoPrime.Analysis.IntegerIntervalComputed
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedLocalControlWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCurvatureWindow

/-! # Checked candidate endpoints for the factored spline mass -/

-- The numeric endpoints are internal inputs of the soundness proof.
set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The candidate outward interval for the suffix starting at index 61440. -/
private def clipEdge61440 : Analysis.IntegerInterval :=
  ⟨8848325862988447081436712214941500731393377587276125720012654280444943807857964,
    8848325862988447081436712214941500733776096912352639933835313579867162036582278⟩

/-- The candidate outward interval for the suffix starting at index 63488. -/
private def clipEdge63488 : Analysis.IntegerInterval :=
  ⟨6229010758246491801324937608741466037972499577001654312601539048435536462812049,
    6229010758246491801324937608741466038956071857218994593332484851479341306349309⟩

/-- The candidate outward interval for the suffix starting at index 65536. -/
private def clipEdge65536 : Analysis.IntegerInterval :=
  ⟨2410119662264768054322340345678148430440382482095913712256194644034054703847708,
    2410119662264768054322340345678148430565505737788788072731870317992238758682008⟩

/-- The candidate outward interval for the suffix starting at index 66560. -/
private def clipEdge66560 : Analysis.IntegerInterval :=
  ⟨0,
    0⟩

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_61440 :
    (let actual := refinedClipPackedCheck 61440 2048 clipEdge63488
     (actual.lower, actual.upper)) =
      (clipEdge61440.lower, clipEdge61440.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_63488 :
    (let actual := refinedClipPackedCheck 63488 2048 clipEdge65536
     (actual.lower, actual.upper)) =
      (clipEdge63488.lower, clipEdge63488.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_65536 :
    (let actual := refinedClipPackedCheck 65536 1024 clipEdge66560
     (actual.lower, actual.upper)) =
      (clipEdge65536.lower, clipEdge65536.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
