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

/-- The candidate outward interval for the suffix starting at index 147456. -/
private def sampleEdge147456 : Analysis.IntegerInterval :=
  ⟨600792892539422774484226804572327854864023804784897900006,
    600792892539422774484226804572327855479227493458799109141⟩

/-- The candidate outward interval for the suffix starting at index 151552. -/
private def sampleEdge151552 : Analysis.IntegerInterval :=
  ⟨491887383588331024266244034151526605124246027344904036078,
    491887383588331024266244034151526605627928942526388649963⟩

/-- The candidate outward interval for the suffix starting at index 155648. -/
private def sampleEdge155648 : Analysis.IntegerInterval :=
  ⟨402723042482932388080302659932722006144729985120162138515,
    402723042482932388080302659932722006557106807699104981978⟩

/-- The candidate outward interval for the suffix starting at index 159744. -/
private def sampleEdge159744 : Analysis.IntegerInterval :=
  ⟨329721391135119443517572878173632994045239588905007497871,
    329721391135119443517572878173632994382860591568127707719⟩

/-- The candidate outward interval for the suffix starting at index 163840. -/
private def sampleEdge163840 : Analysis.IntegerInterval :=
  ⟨269952616949583244026222942277607508347716101150140885094,
    269952616949583244026222942277607508624131374668633508724⟩

/-- The candidate outward interval for the suffix starting at index 167936. -/
private def sampleEdge167936 : Analysis.IntegerInterval :=
  ⟨221017989154185334192110087559968460573046296001194439509,
    221017989154185334192110087559968460799349568952985497436⟩

/-- The candidate outward interval for the suffix starting at index 172032. -/
private def sampleEdge172032 : Analysis.IntegerInterval :=
  ⟨180953589313600038262285415517480770005659510948787909404,
    180953589313600038262285415517480770190933388551386158896⟩

/-- The candidate outward interval for the suffix starting at index 176128. -/
private def sampleEdge176128 : Analysis.IntegerInterval :=
  ⟨148151492386469506325114371969547652594768152323968566050,
    148151492386469506325114371969547652746448643718353607335⟩

/-- The candidate outward interval for the suffix starting at index 180224. -/
private def sampleEdge180224 : Analysis.IntegerInterval :=
  ⟨121295235046605440087477483728624728242354175943714693539,
    121295235046605440087477483728624728366529140108899007009⟩

/-- The candidate outward interval for the suffix starting at index 184320. -/
private def sampleEdge184320 : Analysis.IntegerInterval :=
  ⟨99306981388157895146365840162327574950119928382739035183,
    99306981388157895146365840162327575051773416875081088037⟩

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_147456 :
    (let actual := refinedSamplePackedCheck 147456 4096 sampleEdge151552
     (actual.lower, actual.upper)) =
      (sampleEdge147456.lower, sampleEdge147456.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_151552 :
    (let actual := refinedSamplePackedCheck 151552 4096 sampleEdge155648
     (actual.lower, actual.upper)) =
      (sampleEdge151552.lower, sampleEdge151552.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_155648 :
    (let actual := refinedSamplePackedCheck 155648 4096 sampleEdge159744
     (actual.lower, actual.upper)) =
      (sampleEdge155648.lower, sampleEdge155648.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_159744 :
    (let actual := refinedSamplePackedCheck 159744 4096 sampleEdge163840
     (actual.lower, actual.upper)) =
      (sampleEdge159744.lower, sampleEdge159744.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_163840 :
    (let actual := refinedSamplePackedCheck 163840 4096 sampleEdge167936
     (actual.lower, actual.upper)) =
      (sampleEdge163840.lower, sampleEdge163840.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_167936 :
    (let actual := refinedSamplePackedCheck 167936 4096 sampleEdge172032
     (actual.lower, actual.upper)) =
      (sampleEdge167936.lower, sampleEdge167936.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_172032 :
    (let actual := refinedSamplePackedCheck 172032 4096 sampleEdge176128
     (actual.lower, actual.upper)) =
      (sampleEdge172032.lower, sampleEdge172032.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_176128 :
    (let actual := refinedSamplePackedCheck 176128 4096 sampleEdge180224
     (actual.lower, actual.upper)) =
      (sampleEdge176128.lower, sampleEdge176128.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_180224 :
    (let actual := refinedSamplePackedCheck 180224 4096 sampleEdge184320
     (actual.lower, actual.upper)) =
      (sampleEdge180224.lower, sampleEdge180224.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
