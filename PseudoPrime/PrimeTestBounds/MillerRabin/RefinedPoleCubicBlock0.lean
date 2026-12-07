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

/-- The candidate outward interval for the suffix starting at sample 1. -/
private def poleEdge0 : Analysis.IntegerInterval :=
  ⟨26935917850591797805382924180091166642192, 26935917850591810987722109957974761868757⟩

/-- The candidate outward interval for the suffix starting at sample 2049. -/
private def poleEdge2048 : Analysis.IntegerInterval :=
  ⟨24372626422266465862649952221658965537589, 24372626422266477291396688791815493904242⟩

/-- The candidate outward interval for the suffix starting at sample 4097. -/
private def poleEdge4096 : Analysis.IntegerInterval :=
  ⟨22053264349787359742225264336958011839305, 22053264349787369631754152747640053126608⟩

/-- The candidate outward interval for the suffix starting at sample 6145. -/
private def poleEdge6144 : Analysis.IntegerInterval :=
  ⟨19954618571629982606195644577772024196665, 19954618571629991145960792515489643296658⟩

/-- The candidate outward interval for the suffix starting at sample 8193. -/
private def poleEdge8192 : Analysis.IntegerInterval :=
  ⟨18055684876532320539202696468026680634758, 18055684876532327896539359938822199088462⟩

/-- The candidate outward interval for the suffix starting at sample 10241. -/
private def poleEdge10240 : Analysis.IntegerInterval :=
  ⟨16337456812448104678123300748745156319689, 16337456812448111000741991681855324184234⟩

/-- The candidate outward interval for the suffix starting at sample 12289. -/
private def poleEdge12288 : Analysis.IntegerInterval :=
  ⟨14782732702626822434529118664017589260522, 14782732702626827852735367665390524125756⟩

/-- The candidate outward interval for the suffix starting at sample 14337. -/
private def poleEdge14336 : Analysis.IntegerInterval :=
  ⟨13375962282234210990834650347993591379814, 13375962282234215619504142621397295074780⟩

/-- The candidate outward interval for the suffix starting at sample 16385. -/
private def poleEdge16384 : Analysis.IntegerInterval :=
  ⟨12102821914348241090383081193170991088072, 12102821914348245030719039796254637449851⟩

/-- The candidate outward interval for the suffix starting at sample 18433. -/
private def poleEdge18432 : Analysis.IntegerInterval :=
  ⟨10951321449175884682284447455632543201698, 10951321449175888023381915051382080167560⟩

/-- The candidate outward interval for the suffix starting at sample 20481. -/
private def poleEdge20480 : Analysis.IntegerInterval :=
  ⟨9911176849370910630554278354048300823226, 9911176849370913450753137946180271775775⟩

/-- The candidate outward interval for the suffix starting at sample 22529. -/
private def poleEdge22528 : Analysis.IntegerInterval :=
  ⟨8961484263617791098787347452946218347331, 8961484263617793466989104721743645827241⟩

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_0 :
    (let actual := refinedPoleCheckPacked 0 2048 poleEdge2048
     (actual.lower, actual.upper)) =
        (poleEdge0.lower, poleEdge0.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_2048 :
    (let actual := refinedPoleCheckPacked 2048 2048 poleEdge4096
     (actual.lower, actual.upper)) =
        (poleEdge2048.lower, poleEdge2048.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_4096 :
    (let actual := refinedPoleCheckPacked 4096 2048 poleEdge6144
     (actual.lower, actual.upper)) =
        (poleEdge4096.lower, poleEdge4096.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_6144 :
    (let actual := refinedPoleCheckPacked 6144 2048 poleEdge8192
     (actual.lower, actual.upper)) =
        (poleEdge6144.lower, poleEdge6144.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_8192 :
    (let actual := refinedPoleCheckPacked 8192 2048 poleEdge10240
     (actual.lower, actual.upper)) =
        (poleEdge8192.lower, poleEdge8192.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_10240 :
    (let actual := refinedPoleCheckPacked 10240 2048 poleEdge12288
     (actual.lower, actual.upper)) =
        (poleEdge10240.lower, poleEdge10240.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_12288 :
    (let actual := refinedPoleCheckPacked 12288 2048 poleEdge14336
     (actual.lower, actual.upper)) =
        (poleEdge12288.lower, poleEdge12288.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_14336 :
    (let actual := refinedPoleCheckPacked 14336 2048 poleEdge16384
     (actual.lower, actual.upper)) =
        (poleEdge14336.lower, poleEdge14336.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_16384 :
    (let actual := refinedPoleCheckPacked 16384 2048 poleEdge18432
     (actual.lower, actual.upper)) =
        (poleEdge16384.lower, poleEdge16384.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_18432 :
    (let actual := refinedPoleCheckPacked 18432 2048 poleEdge20480
     (actual.lower, actual.upper)) =
        (poleEdge18432.lower, poleEdge18432.upper) := by
  decide +kernel

-- The kernel reduces at most 2,048 outward Horner steps.
set_option maxRecDepth 16384 in
/-- Check the candidate endpoints against the packed Horner evaluation. -/
theorem checked_cubic_20480 :
    (let actual := refinedPoleCheckPacked 20480 2048 poleEdge22528
     (actual.lower, actual.upper)) =
        (poleEdge20480.lower, poleEdge20480.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
