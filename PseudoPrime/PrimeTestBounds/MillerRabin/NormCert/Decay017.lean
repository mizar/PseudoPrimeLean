/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineDecayEnergy
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineDecayEnergy
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Kernel certificates for consecutive blocks of the rounded decay recurrence. -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.NormCert

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block0 :
    refinedDecayEnergyBlock 136193 10168713438092 512 =
      (154926334722707350469116504446, 9917647008707) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 136705 9917647008707 512 =
      (147370488216846966221394037990, 9672779431540) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 136193 10168713438092 1024 =
      (302296822939554316690510542436, 9672779431540) :=
  refined_decay_energy_join (i := 136193) (m := 512) (n := 512)
    (a := 10168713438092) (b := 9917647008707) (c := 9672779431540)
    (x := 154926334722707350469116504446) (y := 147370488216846966221394037990)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 137217 9672779431540 512 =
      (140183144693504686611695292514, 9433957656404) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 136193 10168713438092 1536 =
      (442479967633059003302205834950, 9433957656404) :=
  refined_decay_energy_join (i := 136193) (m := 1024) (n := 512)
    (a := 10168713438092) (b := 9672779431540) (c := 9433957656404)
    (x := 302296822939554316690510542436) (y := 140183144693504686611695292514)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 137729 9433957656404 512 =
      (133346332050201104547387203114, 9201032411894) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 136193 10168713438092 2048 =
      (575826299683260107849593038064, 9201032411894) :=
  refined_decay_energy_join (i := 136193) (m := 1536) (n := 512)
    (a := 10168713438092) (b := 9433957656404) (c := 9201032411894)
    (x := 442479967633059003302205834950) (y := 133346332050201104547387203114)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 138241 9201032411894 512 =
      (126842954693982071548945721749, 8973858112166) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 136193 10168713438092 2560 =
      (702669254377242179398538759813, 8973858112166) :=
  refined_decay_energy_join (i := 136193) (m := 2048) (n := 512)
    (a := 10168713438092) (b := 9201032411894) (c := 8973858112166)
    (x := 575826299683260107849593038064) (y := 126842954693982071548945721749)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 138753 8973858112166 512 =
      (120656750794329063476820099002, 8752292765888) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 136193 10168713438092 3072 =
      (823326005171571242875358858815, 8752292765888) :=
  refined_decay_energy_join (i := 136193) (m := 2560) (n := 512)
    (a := 10168713438092) (b := 8973858112166) (c := 8752292765888)
    (x := 702669254377242179398538759813) (y := 120656750794329063476820099002)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 139265 8752292765888 512 =
      (114772251619134298757432454194, 8536197887506) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 136193 10168713438092 3584 =
      (938098256790705541632791313009, 8536197887506) :=
  refined_decay_energy_join (i := 136193) (m := 3072) (n := 512)
    (a := 10168713438092) (b := 8752292765888) (c := 8536197887506)
    (x := 823326005171571242875358858815) (y := 114772251619134298757432454194)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 139777 8536197887506 512 =
      (109174742855286498387777879726, 8325438410677) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 136193 10168713438092 4096 =
      (1047272999645992040020569192735, 8325438410677) :=
  refined_decay_energy_join (i := 136193) (m := 3584) (n := 512)
    (a := 10168713438092) (b := 8536197887506) (c := 8325438410677)
    (x := 938098256790705541632791313009) (y := 109174742855286498387777879726)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_17 :
    refinedDecayEnergyBlock 136193 10168713438092 4096 =
      (1047272999645992040020569192735, 8325438410677) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
