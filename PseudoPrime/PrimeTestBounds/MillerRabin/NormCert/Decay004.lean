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
    refinedDecayEnergyBlock 82945 136908893954344 512 =
      (28083844049723860136906212554695, 133528601317852) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 83457 133528601317852 512 =
      (26714178812925749802794055362513, 130231768403943) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 82945 136908893954344 1024 =
      (54798022862649609939700267917208, 130231768403943) :=
  refined_decay_energy_join (i := 82945) (m := 512) (n := 512)
    (a := 136908893954344) (b := 133528601317852) (c := 130231768403943)
    (x := 28083844049723860136906212554695) (y := 26714178812925749802794055362513)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 83969 130231768403943 512 =
      (25411312937975436766079430264776, 127016334584707) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 82945 136908893954344 1536 =
      (80209335800625046705779698181984, 127016334584707) :=
  refined_decay_energy_join (i := 82945) (m := 1024) (n := 512)
    (a := 136908893954344) (b := 130231768403943) (c := 127016334584707)
    (x := 54798022862649609939700267917208) (y := 25411312937975436766079430264776)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 84481 127016334584707 512 =
      (24171988581557052912984632238280, 123880290109353) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 82945 136908893954344 2048 =
      (104381324382182099618764330420264, 123880290109353) :=
  refined_decay_energy_join (i := 82945) (m := 1536) (n := 512)
    (a := 136908893954344) (b := 127016334584707) (c := 123880290109353)
    (x := 80209335800625046705779698181984) (y := 24171988581557052912984632238280)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 84993 123880290109353 512 =
      (22993106787242990686625721404462, 120821674848000) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 82945 136908893954344 2560 =
      (127374431169425090305390051824726, 120821674848000) :=
  refined_decay_energy_join (i := 82945) (m := 2048) (n := 512)
    (a := 136908893954344) (b := 123880290109353) (c := 120821674848000)
    (x := 104381324382182099618764330420264) (y := 22993106787242990686625721404462)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 85505 120821674848000 512 =
      (21871719736496609491869186241445, 117838577066539) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 82945 136908893954344 3072 =
      (149246150905921699797259238066171, 117838577066539) :=
  refined_decay_energy_join (i := 82945) (m := 2560) (n := 512)
    (a := 136908893954344) (b := 120821674848000) (c := 117838577066539)
    (x := 127374431169425090305390051824726) (y := 21871719736496609491869186241445)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 86017 117838577066539 512 =
      (20805023377584956379538442346621, 114929132231751) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 82945 136908893954344 3584 =
      (170051174283506656176797680412792, 114929132231751) :=
  refined_decay_energy_join (i := 82945) (m := 3072) (n := 512)
    (a := 136908893954344) (b := 117838577066539) (c := 114929132231751)
    (x := 149246150905921699797259238066171) (y := 20805023377584956379538442346621)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 86529 114929132231751 512 =
      (19790350413991520565283082265329, 112091521845897) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 82945 136908893954344 4096 =
      (189841524697498176742080762678121, 112091521845897) :=
  refined_decay_energy_join (i := 82945) (m := 3584) (n := 512)
    (a := 136908893954344) (b := 114929132231751) (c := 112091521845897)
    (x := 170051174283506656176797680412792) (y := 19790350413991520565283082265329)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_4 :
    refinedDecayEnergyBlock 82945 136908893954344 4096 =
      (189841524697498176742080762678121, 112091521845897) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
