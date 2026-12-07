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

/-- The candidate outward interval for the suffix starting at index 24576. -/
private def clipEdge24576 : Analysis.IntegerInterval :=
  ⟨2916808191010099822281744502092778714364449263543812445696824065527552092399653,
    2916808191010099822281744502092778724885295701808293909960306153962254308497366⟩

/-- The candidate outward interval for the suffix starting at index 26624. -/
private def clipEdge26624 : Analysis.IntegerInterval :=
  ⟨3223571581145320723107178354387602719846701643941055418206417374297548329945371,
    3223571581145320723107178354387602730813815464295224265562507608516131298213350⟩

/-- The candidate outward interval for the suffix starting at index 28672. -/
private def clipEdge28672 : Analysis.IntegerInterval :=
  ⟨3562597433092502175519024725243358089808432092407678338389699340299765625415672,
    3562597433092502175519024725243358101199311740834322864045531521359035538840229⟩

/-- The candidate outward interval for the suffix starting at index 30720. -/
private def clipEdge30720 : Analysis.IntegerInterval :=
  ⟨3937278970707496317706054487950724178757659052063674676688679708699105453760507,
    3937278970707496317706054487950724190540133860040540886644848689087767933270301⟩

/-- The candidate outward interval for the suffix starting at index 32768. -/
private def clipEdge32768 : Analysis.IntegerInterval :=
  ⟨4351361859985103492638897233654137397360735224791287787474258572512562991264930,
    4351361859985103492638897233654137409491180674874729192386341429183682943868293⟩

/-- The candidate outward interval for the suffix starting at index 34816. -/
private def clipEdge34816 : Analysis.IntegerInterval :=
  ⟨4808992212382724763052410528469055891448401270948718515799805978077495584010012,
    4808992212382724763052410528469055903869686701298995565800853307285842178143719⟩

/-- The candidate outward interval for the suffix starting at index 36864. -/
private def clipEdge36864 : Analysis.IntegerInterval :=
  ⟨5314724822975466976762344164196905075409813112876830552788337353367784817395904,
    5314724822975466976762344164196905088048942191602408122446464208732339147249870⟩

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_24576 :
    (let actual := refinedClipPackedCheck 24576 2048 clipEdge26624
     (actual.lower, actual.upper)) =
      (clipEdge24576.lower, clipEdge24576.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_26624 :
    (let actual := refinedClipPackedCheck 26624 2048 clipEdge28672
     (actual.lower, actual.upper)) =
      (clipEdge26624.lower, clipEdge26624.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_28672 :
    (let actual := refinedClipPackedCheck 28672 2048 clipEdge30720
     (actual.lower, actual.upper)) =
      (clipEdge28672.lower, clipEdge28672.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_30720 :
    (let actual := refinedClipPackedCheck 30720 2048 clipEdge32768
     (actual.lower, actual.upper)) =
      (clipEdge30720.lower, clipEdge30720.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_32768 :
    (let actual := refinedClipPackedCheck 32768 2048 clipEdge34816
     (actual.lower, actual.upper)) =
      (clipEdge32768.lower, clipEdge32768.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_34816 :
    (let actual := refinedClipPackedCheck 34816 2048 clipEdge36864
     (actual.lower, actual.upper)) =
      (clipEdge34816.lower, clipEdge34816.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
