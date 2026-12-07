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

/-- The candidate outward interval for the suffix starting at index 49152. -/
private def clipEdge49152 : Analysis.IntegerInterval :=
  ⟨9587490353770363348533274536324193814575572138773445998813992218949880554036447,
    9587490353770363348533274536324193825717882745620511739908233027602811047096255⟩

/-- The candidate outward interval for the suffix starting at index 51200. -/
private def clipEdge51200 : Analysis.IntegerInterval :=
  ⟨10378473147618653554681357875600995111170114788800953734222935279646809845093914,
    10378473147618653554681357875600995121333496466651133842474542718417565252448412⟩

/-- The candidate outward interval for the suffix starting at index 53248. -/
private def clipEdge53248 : Analysis.IntegerInterval :=
  ⟨11009920363000992249908308636497849816143397082630453776374597104521582993664902,
    11009920363000992249908308636497849825069096215741303114978208212880587520801068⟩

/-- The candidate outward interval for the suffix starting at index 55296. -/
private def clipEdge55296 : Analysis.IntegerInterval :=
  ⟨11343399496617876542437588863052423348630763104336431267790850911458155421040797,
    11343399496617876542437588863052423356081303171306392208539412691350818047674718⟩

/-- The candidate outward interval for the suffix starting at index 57344. -/
private def clipEdge57344 : Analysis.IntegerInterval :=
  ⟨11216044683334235997506305894444888099699229875344152519453020335443127432672046,
    11216044683334235997506305894444888105493162041023325470022317752466616005244703⟩

/-- The candidate outward interval for the suffix starting at index 59392. -/
private def clipEdge59392 : Analysis.IntegerInterval :=
  ⟨10447518797689539198280766913588179949927611963937345752727187593554532176490220,
    10447518797689539198280766913588179953982477961372178294065236644788689817050186⟩

/-- The candidate outward interval for the suffix starting at index 61440. -/
private def clipEdge61440 : Analysis.IntegerInterval :=
  ⟨8848325862988447081436712214941500731393377587276125720012654280444943807857964,
    8848325862988447081436712214941500733776096912352639933835313579867162036582278⟩

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_49152 :
    (let actual := refinedClipPackedCheck 49152 2048 clipEdge51200
     (actual.lower, actual.upper)) =
      (clipEdge49152.lower, clipEdge49152.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_51200 :
    (let actual := refinedClipPackedCheck 51200 2048 clipEdge53248
     (actual.lower, actual.upper)) =
      (clipEdge51200.lower, clipEdge51200.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_53248 :
    (let actual := refinedClipPackedCheck 53248 2048 clipEdge55296
     (actual.lower, actual.upper)) =
      (clipEdge53248.lower, clipEdge53248.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_55296 :
    (let actual := refinedClipPackedCheck 55296 2048 clipEdge57344
     (actual.lower, actual.upper)) =
      (clipEdge55296.lower, clipEdge55296.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_57344 :
    (let actual := refinedClipPackedCheck 57344 2048 clipEdge59392
     (actual.lower, actual.upper)) =
      (clipEdge57344.lower, clipEdge57344.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_59392 :
    (let actual := refinedClipPackedCheck 59392 2048 clipEdge61440
     (actual.lower, actual.upper)) =
      (clipEdge59392.lower, clipEdge59392.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
