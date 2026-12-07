/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPolePackedEval
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow

/-! # The positive pole certificate on a cubic sample interval -/

-- The checked endpoints are internal inputs of the soundness proof.
set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The candidate outward interval for the suffix starting at sample 22529. -/
private def poleEdge22528 : Analysis.IntegerInterval :=
  ⟨8961484263617791098787347452946218347331, 8961484263617793466989104721743645827241⟩

/-- The candidate outward interval for the suffix starting at sample 24577. -/
private def poleEdge24576 : Analysis.IntegerInterval :=
  ⟨8076314988467907684877582741127674082950, 8076314988467909661927469642654234950132⟩

/-- The candidate outward interval for the suffix starting at sample 26625. -/
private def poleEdge26624 : Analysis.IntegerInterval :=
  ⟨7240657624740697230936925224769692601955, 7240657624740698870806665996083907424123⟩

/-- The candidate outward interval for the suffix starting at sample 28673. -/
private def poleEdge28672 : Analysis.IntegerInterval :=
  ⟨6451915553823598079811273430863322361087, 6451915553823599430408744994188261433140⟩

/-- The candidate outward interval for the suffix starting at sample 30721. -/
private def poleEdge30720 : Analysis.IntegerInterval :=
  ⟨5709746678691295573043043797978672096022, 5709746678691296676805010145401245824155⟩

/-- The candidate outward interval for the suffix starting at sample 32769. -/
private def poleEdge32768 : Analysis.IntegerInterval :=
  ⟨5013808499650196430193323514780109903996, 5013808499650197324615429849162591591662⟩

/-- The candidate outward interval for the suffix starting at sample 34817. -/
private def poleEdge34816 : Analysis.IntegerInterval :=
  ⟨4364746641281418567876189258697909767880, 4364746641281419285979741800921260475930⟩

/-- The candidate outward interval for the suffix starting at sample 36865. -/
private def poleEdge36864 : Analysis.IntegerInterval :=
  ⟨3763784984078836405276089442119874407898, 3763784984078836976015061973143011671945⟩

/-- The candidate outward interval for the suffix starting at sample 38913. -/
private def poleEdge38912 : Analysis.IntegerInterval :=
  ⟨3212485016582384841632297406007731982934, 3212485016582385290252760414205266487256⟩

/-- The candidate outward interval for the suffix starting at sample 40961. -/
private def poleEdge40960 : Analysis.IntegerInterval :=
  ⟨2712492449009100510601420407937383481028, 2712492449009100858962820409847585050329⟩

/-- The candidate outward interval for the suffix starting at sample 43009. -/
private def poleEdge43008 : Analysis.IntegerInterval :=
  ⟨2265496606291016325793069935988182339749, 2265496606291016592658051399289890421339⟩

/-- The candidate outward interval for the suffix starting at sample 45057. -/
private def poleEdge45056 : Analysis.IntegerInterval :=
  ⟨1872694100492783338707933245537477098033, 1872694100492783540006787726790058085040⟩

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_22528 :
    (let actual := refinedPoleCheckPacked 22528 2048 poleEdge24576
     (actual.lower, actual.upper)) =
        (poleEdge22528.lower, poleEdge22528.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_24576 :
    (let actual := refinedPoleCheckPacked 24576 2048 poleEdge26624
     (actual.lower, actual.upper)) =
        (poleEdge24576.lower, poleEdge24576.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_26624 :
    (let actual := refinedPoleCheckPacked 26624 2048 poleEdge28672
     (actual.lower, actual.upper)) =
        (poleEdge26624.lower, poleEdge26624.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_28672 :
    (let actual := refinedPoleCheckPacked 28672 2048 poleEdge30720
     (actual.lower, actual.upper)) =
        (poleEdge28672.lower, poleEdge28672.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_30720 :
    (let actual := refinedPoleCheckPacked 30720 2048 poleEdge32768
     (actual.lower, actual.upper)) =
        (poleEdge30720.lower, poleEdge30720.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_32768 :
    (let actual := refinedPoleCheckPacked 32768 2048 poleEdge34816
     (actual.lower, actual.upper)) =
        (poleEdge32768.lower, poleEdge32768.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_34816 :
    (let actual := refinedPoleCheckPacked 34816 2048 poleEdge36864
     (actual.lower, actual.upper)) =
        (poleEdge34816.lower, poleEdge34816.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_36864 :
    (let actual := refinedPoleCheckPacked 36864 2048 poleEdge38912
     (actual.lower, actual.upper)) =
        (poleEdge36864.lower, poleEdge36864.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_38912 :
    (let actual := refinedPoleCheckPacked 38912 2048 poleEdge40960
     (actual.lower, actual.upper)) =
        (poleEdge38912.lower, poleEdge38912.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_40960 :
    (let actual := refinedPoleCheckPacked 40960 2048 poleEdge43008
     (actual.lower, actual.upper)) =
        (poleEdge40960.lower, poleEdge40960.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_43008 :
    (let actual := refinedPoleCheckPacked 43008 2048 poleEdge45056
     (actual.lower, actual.upper)) =
        (poleEdge43008.lower, poleEdge43008.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
