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

/-- The candidate outward interval for the suffix starting at sample 45057. -/
private def poleEdge45056 : Analysis.IntegerInterval :=
  ⟨1872694100492783338707933245537477098033, 1872694100492783540006787726790058085040⟩

/-- The candidate outward interval for the suffix starting at sample 47105. -/
private def poleEdge47104 : Analysis.IntegerInterval :=
  ⟨1532778081935571585782481560463113016140, 1532778081935571734880568707881893020385⟩

/-- The candidate outward interval for the suffix starting at sample 49153. -/
private def poleEdge49152 : Analysis.IntegerInterval :=
  ⟨1240912585911458212341786387765206638141, 1240912585911458320344929008561092485049⟩

/-- The candidate outward interval for the suffix starting at sample 51201. -/
private def poleEdge51200 : Analysis.IntegerInterval :=
  ⟨990775519362385246503197468727022823945, 990775519362385322586786163055675352036⟩

/-- The candidate outward interval for the suffix starting at sample 53249. -/
private def poleEdge53248 : Analysis.IntegerInterval :=
  ⟨776963731678377095350897191185346687215, 776963731678377147059431979359580597535⟩

/-- The candidate outward interval for the suffix starting at sample 55297. -/
private def poleEdge55296 : Analysis.IntegerInterval :=
  ⟨594870519558612719755742893145947190492, 594870519558612753254281584468134432744⟩

/-- The candidate outward interval for the suffix starting at sample 57345. -/
private def poleEdge57344 : Analysis.IntegerInterval :=
  ⟨440395958591545270625147451350085195181, 440395958591545290915407209354040349137⟩

/-- The candidate outward interval for the suffix starting at sample 59393. -/
private def poleEdge59392 : Analysis.IntegerInterval :=
  ⟨309934230356767858084244542937599023252, 309934230356767869190196583741636633421⟩

/-- The candidate outward interval for the suffix starting at sample 61441. -/
private def poleEdge61440 : Analysis.IntegerInterval :=
  ⟨200314368796630284164766354289022274411, 200314368796630289291562619041996330814⟩

/-- The candidate outward interval for the suffix starting at sample 63489. -/
private def poleEdge63488 : Analysis.IntegerInterval :=
  ⟨108751166268543516571117957835008481334, 108751166268543518240910798318320943079⟩

/-- The candidate outward interval for the suffix starting at sample 65537. -/
private def poleEdge65536 : Analysis.IntegerInterval :=
  ⟨32800717912693169196862305643853985000, 32800717912693169364629840663413970140⟩

/-- The candidate outward interval for the suffix starting at sample 66561. -/
private def poleEdge66560 : Analysis.IntegerInterval :=
  ⟨0, 0⟩

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_45056 :
    (let actual := refinedPoleCheckPacked 45056 2048 poleEdge47104
     (actual.lower, actual.upper)) =
        (poleEdge45056.lower, poleEdge45056.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_47104 :
    (let actual := refinedPoleCheckPacked 47104 2048 poleEdge49152
     (actual.lower, actual.upper)) =
        (poleEdge47104.lower, poleEdge47104.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_49152 :
    (let actual := refinedPoleCheckPacked 49152 2048 poleEdge51200
     (actual.lower, actual.upper)) =
        (poleEdge49152.lower, poleEdge49152.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_51200 :
    (let actual := refinedPoleCheckPacked 51200 2048 poleEdge53248
     (actual.lower, actual.upper)) =
        (poleEdge51200.lower, poleEdge51200.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_53248 :
    (let actual := refinedPoleCheckPacked 53248 2048 poleEdge55296
     (actual.lower, actual.upper)) =
        (poleEdge53248.lower, poleEdge53248.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_55296 :
    (let actual := refinedPoleCheckPacked 55296 2048 poleEdge57344
     (actual.lower, actual.upper)) =
        (poleEdge55296.lower, poleEdge55296.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_57344 :
    (let actual := refinedPoleCheckPacked 57344 2048 poleEdge59392
     (actual.lower, actual.upper)) =
        (poleEdge57344.lower, poleEdge57344.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_59392 :
    (let actual := refinedPoleCheckPacked 59392 2048 poleEdge61440
     (actual.lower, actual.upper)) =
        (poleEdge59392.lower, poleEdge59392.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_61440 :
    (let actual := refinedPoleCheckPacked 61440 2048 poleEdge63488
     (actual.lower, actual.upper)) =
        (poleEdge61440.lower, poleEdge61440.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_63488 :
    (let actual := refinedPoleCheckPacked 63488 2048 poleEdge65536
     (actual.lower, actual.upper)) =
        (poleEdge63488.lower, poleEdge63488.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_65536 :
    (let actual := refinedPoleCheckPacked 65536 1024 poleEdge66560
     (actual.lower, actual.upper)) =
        (poleEdge65536.lower, poleEdge65536.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
