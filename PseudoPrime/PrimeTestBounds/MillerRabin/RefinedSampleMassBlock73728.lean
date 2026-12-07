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

/-- The candidate outward interval for the suffix starting at index 73728. -/
private def sampleEdge73728 : Analysis.IntegerInterval :=
  ⟨21987980377942909782258876667203728521322461016437804506169,
    21987980377942909782258876667203728543838152570360159679596⟩

/-- The candidate outward interval for the suffix starting at index 77824. -/
private def sampleEdge77824 : Analysis.IntegerInterval :=
  ⟨18002235726393904987673371722623040904314919777456276231194,
    18002235726393904987673371722623040922749208742457209374021⟩

/-- The candidate outward interval for the suffix starting at index 81920. -/
private def sampleEdge81920 : Analysis.IntegerInterval :=
  ⟨14738984004970631588765524698763019986760452240166981147623,
    14738984004970631588765524698763020001853171363081501040852⟩

/-- The candidate outward interval for the suffix starting at index 86016. -/
private def sampleEdge86016 : Analysis.IntegerInterval :=
  ⟨12067259463985549060342195570344940785411334660154983492918,
    12067259463985549060342195570344940797768207757661470896392⟩

/-- The candidate outward interval for the suffix starting at index 90112. -/
private def sampleEdge90112 : Analysis.IntegerInterval :=
  ⟨9879836416503748512030668353283182360386937286272887363770,
    9879836416503748512030668353283182370503889068663930545451⟩

/-- The candidate outward interval for the suffix starting at index 94208. -/
private def sampleEdge94208 : Analysis.IntegerInterval :=
  ⟨8088925895033881026396251931807059434032439664480654293834,
    8088925895033881026396251931807059442315498935796002633771⟩

/-- The candidate outward interval for the suffix starting at index 98304. -/
private def sampleEdge98304 : Analysis.IntegerInterval :=
  ⟨6622652372007973857626207889115393497077237340295473355175,
    6622652372007973857626207889115393503858832360131422675409⟩

/-- The candidate outward interval for the suffix starting at index 102400. -/
private def sampleEdge102400 : Analysis.IntegerInterval :=
  ⟨5422169142486983935119523274977677240494677019600339044528,
    5422169142486983935119523274977677246046977016692772512326⟩

/-- The candidate outward interval for the suffix starting at index 106496. -/
private def sampleEdge106496 : Analysis.IntegerInterval :=
  ⟨4439296599267481018288047295159436529706435572958567924226,
    4439296599267481018288047295159436534252273852336510973800⟩

/-- The candidate outward interval for the suffix starting at index 110592. -/
private def sampleEdge110592 : Analysis.IntegerInterval :=
  ⟨3634588616074597360448219070390829279276070383621801468013,
    3634588616074597360448219070390829282997887409988839333010⟩

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_73728 :
    (let actual := refinedSamplePackedCheck 73728 4096 sampleEdge77824
     (actual.lower, actual.upper)) =
      (sampleEdge73728.lower, sampleEdge73728.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_77824 :
    (let actual := refinedSamplePackedCheck 77824 4096 sampleEdge81920
     (actual.lower, actual.upper)) =
      (sampleEdge77824.lower, sampleEdge77824.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_81920 :
    (let actual := refinedSamplePackedCheck 81920 4096 sampleEdge86016
     (actual.lower, actual.upper)) =
      (sampleEdge81920.lower, sampleEdge81920.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_86016 :
    (let actual := refinedSamplePackedCheck 86016 4096 sampleEdge90112
     (actual.lower, actual.upper)) =
      (sampleEdge86016.lower, sampleEdge86016.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_90112 :
    (let actual := refinedSamplePackedCheck 90112 4096 sampleEdge94208
     (actual.lower, actual.upper)) =
      (sampleEdge90112.lower, sampleEdge90112.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_94208 :
    (let actual := refinedSamplePackedCheck 94208 4096 sampleEdge98304
     (actual.lower, actual.upper)) =
      (sampleEdge94208.lower, sampleEdge94208.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_98304 :
    (let actual := refinedSamplePackedCheck 98304 4096 sampleEdge102400
     (actual.lower, actual.upper)) =
      (sampleEdge98304.lower, sampleEdge98304.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_102400 :
    (let actual := refinedSamplePackedCheck 102400 4096 sampleEdge106496
     (actual.lower, actual.upper)) =
      (sampleEdge102400.lower, sampleEdge102400.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_sample_106496 :
    (let actual := refinedSamplePackedCheck 106496 4096 sampleEdge110592
     (actual.lower, actual.upper)) =
      (sampleEdge106496.lower, sampleEdge106496.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
