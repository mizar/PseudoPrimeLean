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

/-- The candidate outward interval for the suffix starting at index 0. -/
private def clipEdge0 : Analysis.IntegerInterval :=
  ⟨878525745336074993690284477349940800377033877479123003450778510970301329510965,
    878525745336074993690284477349940805705022226059739833305771167659208112905952⟩

/-- The candidate outward interval for the suffix starting at index 2048. -/
private def clipEdge2048 : Analysis.IntegerInterval :=
  ⟨970921104525297745008984972022459688435145175046930930947794315932763770141734,
    970921104525297745008984972022459694124628598089159574201344900826559745018815⟩

/-- The candidate outward interval for the suffix starting at index 4096. -/
private def clipEdge4096 : Analysis.IntegerInterval :=
  ⟨1073033768466406499313575337843144974201541231850818643868349376595926670038600,
    1073033768466406499313575337843144980269624803488888095017526900223446490282883⟩

/-- The candidate outward interval for the suffix starting at index 6144. -/
private def clipEdge6144 : Analysis.IntegerInterval :=
  ⟨1185885715020267989185318159559372733885509728642442046912232803627810304188466,
    1185885715020267989185318159559372740348897966886291656567525413970496626084395⟩

/-- The candidate outward interval for the suffix starting at index 8192. -/
private def clipEdge8192 : Analysis.IntegerInterval :=
  ⟨1310606404399758338383650146149057530148563093130213173727425308876298928635688,
    1310606404399758338383650146149057537023286508264093849005267848942467773005341⟩

/-- The candidate outward interval for the suffix starting at index 10240. -/
private def clipEdge10240 : Analysis.IntegerInterval :=
  ⟨1448444083181956822341973368837898383009460971508560506006122451472845527958257,
    1448444083181956822341973368837898390310549526697786568771895245645710431330775⟩

/-- The candidate outward interval for the suffix starting at index 12288. -/
private def clipEdge12288 : Analysis.IntegerInterval :=
  ⟨1600778277176390186791951509231123141329056126730843683873091648831968047673957,
    1600778277176390186791951509231123149070151468881012541820364628395933898963953⟩

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_0 :
    (let actual := refinedClipPackedCheck 0 2048 clipEdge2048
     (actual.lower, actual.upper)) =
      (clipEdge0.lower, clipEdge0.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_2048 :
    (let actual := refinedClipPackedCheck 2048 2048 clipEdge4096
     (actual.lower, actual.upper)) =
      (clipEdge2048.lower, clipEdge2048.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_4096 :
    (let actual := refinedClipPackedCheck 4096 2048 clipEdge6144
     (actual.lower, actual.upper)) =
      (clipEdge4096.lower, clipEdge4096.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_6144 :
    (let actual := refinedClipPackedCheck 6144 2048 clipEdge8192
     (actual.lower, actual.upper)) =
      (clipEdge6144.lower, clipEdge6144.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_8192 :
    (let actual := refinedClipPackedCheck 8192 2048 clipEdge10240
     (actual.lower, actual.upper)) =
      (clipEdge8192.lower, clipEdge8192.upper) := by
  decide +kernel

-- Unfold the bounded local Horner computation and its digits.
set_option maxRecDepth 32768 in
/-- Check both candidate endpoints using the packed window. -/
theorem checked_clip_10240 :
    (let actual := refinedClipPackedCheck 10240 2048 clipEdge12288
     (actual.lower, actual.upper)) =
      (clipEdge10240.lower, clipEdge10240.upper) := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
