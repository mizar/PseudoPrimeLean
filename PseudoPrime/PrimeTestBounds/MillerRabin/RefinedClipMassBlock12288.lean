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

/-- The candidate outward interval for the suffix starting at index 12288. -/
private def clipEdge12288 : Analysis.IntegerInterval :=
  ⟨1600778277176390186791951509231123141329056126730843683873091648831968047673957,
    1600778277176390186791951509231123149070151468881012541820364628395933898963953⟩

/-- The candidate outward interval for the suffix starting at index 14336. -/
private def clipEdge14336 : Analysis.IntegerInterval :=
  ⟨1769133598167637352893928906983060015044516833779168957129950701259656385084829,
    1769133598167637352893928906983060023237414027297329648508760313242869006068448⟩

/-- The candidate outward interval for the suffix starting at index 16384. -/
private def clipEdge16384 : Analysis.IntegerInterval :=
  ⟨1955195002875996622554293811774271003647496012960807352571730801435664296387018,
    1955195002875996622554293811774271012301604237002840214381567563050659564432213⟩

/-- The candidate outward interval for the suffix starting at index 18432. -/
private def clipEdge18432 : Analysis.IntegerInterval :=
  ⟨2160824655580989861017888071930921126308555390034042337660362373802329177865127,
    2160824655580989861017888071930921135430265622775031874121446317817237130794165⟩

/-- The candidate outward interval for the suffix starting at index 20480. -/
private def clipEdge20480 : Analysis.IntegerInterval :=
  ⟨2388080567933043667525807865509451136224402306987483537265644399724282171873672,
    2388080567933043667525807865509451145816348397602172502005813308417346069134543⟩

/-- The candidate outward interval for the suffix starting at index 22528. -/
private def clipEdge22528 : Analysis.IntegerInterval :=
  ⟨2639237193361695947358293787461209794653837814726566209957201775318063433191595,
    2639237193361695947358293787461209804714035511556357746594859199880262935959441⟩

/-- The candidate outward interval for the suffix starting at index 24576. -/
private def clipEdge24576 : Analysis.IntegerInterval :=
  ⟨2916808191010099822281744502092778714364449263543812445696824065527552092399653,
    2916808191010099822281744502092778724885295701808293909960306153962254308497366⟩

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_12288 :
    (let actual := refinedClipPackedCheck 12288 2048 clipEdge14336
     (actual.lower, actual.upper)) =
      (clipEdge12288.lower, clipEdge12288.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_14336 :
    (let actual := refinedClipPackedCheck 14336 2048 clipEdge16384
     (actual.lower, actual.upper)) =
      (clipEdge14336.lower, clipEdge14336.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_16384 :
    (let actual := refinedClipPackedCheck 16384 2048 clipEdge18432
     (actual.lower, actual.upper)) =
      (clipEdge16384.lower, clipEdge16384.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_18432 :
    (let actual := refinedClipPackedCheck 18432 2048 clipEdge20480
     (actual.lower, actual.upper)) =
      (clipEdge18432.lower, clipEdge18432.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_20480 :
    (let actual := refinedClipPackedCheck 20480 2048 clipEdge22528
     (actual.lower, actual.upper)) =
      (clipEdge20480.lower, clipEdge20480.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_22528 :
    (let actual := refinedClipPackedCheck 22528 2048 clipEdge24576
     (actual.lower, actual.upper)) =
      (clipEdge22528.lower, clipEdge22528.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
