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

/-- The candidate outward interval for the suffix starting at index 36864. -/
private def sampleEdge36864 : Analysis.IntegerInterval :=
  ⟨125302317514703669717437817388484247217383761682687297183051,
    125302317514703669717437817388484247352156762284375744934791⟩

/-- The candidate outward interval for the suffix starting at index 40960. -/
private def sampleEdge40960 : Analysis.IntegerInterval :=
  ⟨107987165863400095137751707755541538321303381095665239647164,
    107987165863400095137751707755541538432742753838901417844953⟩

/-- The candidate outward interval for the suffix starting at index 45056. -/
private def sampleEdge45056 : Analysis.IntegerInterval :=
  ⟨89196548991967737236883339902757924251116896429048971067046,
    89196548991967737236883339902757924342423003539817670050301⟩

/-- The candidate outward interval for the suffix starting at index 49152. -/
private def sampleEdge49152 : Analysis.IntegerInterval :=
  ⟨72996122212019440493370682077039603464064704311643070452615,
    72996122212019440493370682077039603538818775114629559240173⟩

/-- The candidate outward interval for the suffix starting at index 53248. -/
private def sampleEdge53248 : Analysis.IntegerInterval :=
  ⟨59769259468187821260985103819012918730639565492213398328767,
    59769259468187821260985103819012918791843582082475852175214⟩

/-- The candidate outward interval for the suffix starting at index 57344. -/
private def sampleEdge57344 : Analysis.IntegerInterval :=
  ⟨48935218935684800620071623001380189719965503527497393024092,
    48935218935684800620071623001380189770075129017838900131043⟩

/-- The candidate outward interval for the suffix starting at index 61440. -/
private def sampleEdge61440 : Analysis.IntegerInterval :=
  ⟨40064758468101884939918565901002237523905932707594190960918,
    40064758468101884939918565901002237564932209044418002465415⟩

/-- The candidate outward interval for the suffix starting at index 65536. -/
private def sampleEdge65536 : Analysis.IntegerInterval :=
  ⟨32802222357851732928337522941078432359506258566543150479365,
    32802222357851732928337522941078432393095724161644588595766⟩

/-- The candidate outward interval for the suffix starting at index 69632. -/
private def sampleEdge69632 : Analysis.IntegerInterval :=
  ⟨26856179887446804432445370299625739267587398387809708902072,
    26856179887446804432445370299625739295088126293644510257799⟩

/-- The candidate outward interval for the suffix starting at index 73728. -/
private def sampleEdge73728 : Analysis.IntegerInterval :=
  ⟨21987980377942909782258876667203728521322461016437804506169,
    21987980377942909782258876667203728543838152570360159679596⟩

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_36864 :
    (let actual := refinedSamplePackedCheck 36864 4096 sampleEdge40960
     (actual.lower, actual.upper)) =
      (sampleEdge36864.lower, sampleEdge36864.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_40960 :
    (let actual := refinedSamplePackedCheck 40960 4096 sampleEdge45056
     (actual.lower, actual.upper)) =
      (sampleEdge40960.lower, sampleEdge40960.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_45056 :
    (let actual := refinedSamplePackedCheck 45056 4096 sampleEdge49152
     (actual.lower, actual.upper)) =
      (sampleEdge45056.lower, sampleEdge45056.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_49152 :
    (let actual := refinedSamplePackedCheck 49152 4096 sampleEdge53248
     (actual.lower, actual.upper)) =
      (sampleEdge49152.lower, sampleEdge49152.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_53248 :
    (let actual := refinedSamplePackedCheck 53248 4096 sampleEdge57344
     (actual.lower, actual.upper)) =
      (sampleEdge53248.lower, sampleEdge53248.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_57344 :
    (let actual := refinedSamplePackedCheck 57344 4096 sampleEdge61440
     (actual.lower, actual.upper)) =
      (sampleEdge57344.lower, sampleEdge57344.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_61440 :
    (let actual := refinedSamplePackedCheck 61440 4096 sampleEdge65536
     (actual.lower, actual.upper)) =
      (sampleEdge61440.lower, sampleEdge61440.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_65536 :
    (let actual := refinedSamplePackedCheck 65536 4096 sampleEdge69632
     (actual.lower, actual.upper)) =
      (sampleEdge65536.lower, sampleEdge65536.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_69632 :
    (let actual := refinedSamplePackedCheck 69632 4096 sampleEdge73728
     (actual.lower, actual.upper)) =
      (sampleEdge69632.lower, sampleEdge69632.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
