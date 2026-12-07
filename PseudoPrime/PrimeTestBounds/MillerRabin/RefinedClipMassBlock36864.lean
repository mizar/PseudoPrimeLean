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

/-- The candidate outward interval for the suffix starting at index 36864. -/
private def clipEdge36864 : Analysis.IntegerInterval :=
  ⟨5314724822975466976762344164196905075409813112876830552788337353367784817395904,
    5314724822975466976762344164196905088048942191602408122446464208732339147249870⟩

/-- The candidate outward interval for the suffix starting at index 38912. -/
private def clipEdge38912 : Analysis.IntegerInterval :=
  ⟨5873290386783053417951078558584221723722053214030230741137055897753040139337327,
    5873290386783053417951078558584221736487493827523300556677267941345888708925458⟩

/-- The candidate outward interval for the suffix starting at index 40960. -/
private def clipEdge40960 : Analysis.IntegerInterval :=
  ⟨6490397843639742016538882512991154136066613545332569383617323498376044322175659,
    6490397843639742016538882512991154148845257225499013887305611451732661138751279⟩

/-- The candidate outward interval for the suffix starting at index 43008. -/
private def clipEdge43008 : Analysis.IntegerInterval :=
  ⟨7172993162394706270011777388697587503932156112856752045286620568898110496273709,
    7172993162394706270011777388697587516585640716971545542784674272270754521758038⟩

/-- The candidate outward interval for the suffix starting at index 45056. -/
private def clipEdge45056 : Analysis.IntegerInterval :=
  ⟨7927216128205558592504213837967423973253150288513797688703212495420391476784402,
    7927216128205558592504213837967423985613807968867852671521510294867179590990112⟩

/-- The candidate outward interval for the suffix starting at index 47104. -/
private def clipEdge47104 : Analysis.IntegerInterval :=
  ⟨8745557783075108336164227556717906696258556130835166798757754179031877763986810,
    8745557783075108336164227556717906708125885159697843113963512284098804946754827⟩

/-- The candidate outward interval for the suffix starting at index 49152. -/
private def clipEdge49152 : Analysis.IntegerInterval :=
  ⟨9587490353770363348533274536324193814575572138773445998813992218949880554036447,
    9587490353770363348533274536324193825717882745620511739908233027602811047096255⟩

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_36864 :
    (let actual := refinedClipPackedCheck 36864 2048 clipEdge38912
     (actual.lower, actual.upper)) =
      (clipEdge36864.lower, clipEdge36864.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_38912 :
    (let actual := refinedClipPackedCheck 38912 2048 clipEdge40960
     (actual.lower, actual.upper)) =
      (clipEdge38912.lower, clipEdge38912.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_40960 :
    (let actual := refinedClipPackedCheck 40960 2048 clipEdge43008
     (actual.lower, actual.upper)) =
      (clipEdge40960.lower, clipEdge40960.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_43008 :
    (let actual := refinedClipPackedCheck 43008 2048 clipEdge45056
     (actual.lower, actual.upper)) =
      (clipEdge43008.lower, clipEdge43008.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_45056 :
    (let actual := refinedClipPackedCheck 45056 2048 clipEdge47104
     (actual.lower, actual.upper)) =
      (clipEdge45056.lower, clipEdge45056.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_47104 :
    (let actual := refinedClipPackedCheck 47104 2048 clipEdge49152
     (actual.lower, actual.upper)) =
      (clipEdge47104.lower, clipEdge47104.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
