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
    refinedDecayEnergyBlock 201729 414499171077 512 =
      (257418977905053454839216810, 404265150070) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 202241 404265150070 512 =
      (244864506208801160638286464, 394283807948) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 201729 414499171077 1024 =
      (502283484113854615477503274, 394283807948) :=
  refined_decay_energy_join (i := 201729) (m := 512) (n := 512)
    (a := 414499171077) (b := 404265150070) (c := 394283807948)
    (x := 257418977905053454839216810) (y := 244864506208801160638286464)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 202753 394283807948 512 =
      (232922323311995389799495018, 384548906050) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 201729 414499171077 1536 =
      (735205807425850005276998292, 384548906050) :=
  refined_decay_energy_join (i := 201729) (m := 1024) (n := 512)
    (a := 414499171077) (b := 394283807948) (c := 384548906050)
    (x := 502283484113854615477503274) (y := 232922323311995389799495018)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 203265 384548906050 512 =
      (221562567569812016301791410, 375054359737) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 201729 414499171077 2048 =
      (956768374995662021578789702, 375054359737) :=
  refined_decay_energy_join (i := 201729) (m := 1536) (n := 512)
    (a := 414499171077) (b := 384548906050) (c := 375054359737)
    (x := 735205807425850005276998292) (y := 221562567569812016301791410)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 203777 375054359737 512 =
      (210756833647002728099240405, 365794234609) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 201729 414499171077 2560 =
      (1167525208642664749678030107, 365794234609) :=
  refined_decay_energy_join (i := 201729) (m := 2048) (n := 512)
    (a := 414499171077) (b := 375054359737) (c := 365794234609)
    (x := 956768374995662021578789702) (y := 210756833647002728099240405)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 204289 365794234609 512 =
      (200478101580457559930960195, 356762742771) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 201729 414499171077 3072 =
      (1368003310223122309608990302, 356762742771) :=
  refined_decay_energy_join (i := 201729) (m := 2560) (n := 512)
    (a := 414499171077) (b := 365794234609) (c := 356762742771)
    (x := 1167525208642664749678030107) (y := 200478101580457559930960195)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 204801 356762742771 512 =
      (190700669190147771640701824, 347954239269) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 201729 414499171077 3584 =
      (1558703979413270081249692126, 347954239269) :=
  refined_decay_energy_join (i := 201729) (m := 3072) (n := 512)
    (a := 414499171077) (b := 356762742771) (c := 347954239269)
    (x := 1368003310223122309608990302) (y := 190700669190147771640701824)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 205313 347954239269 512 =
      (181400087808569676555715610, 339363218489) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 201729 414499171077 4096 =
      (1740104067221839757805407736, 339363218489) :=
  refined_decay_energy_join (i := 201729) (m := 3584) (n := 512)
    (a := 414499171077) (b := 347954239269) (c := 339363218489)
    (x := 1558703979413270081249692126) (y := 181400087808569676555715610)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_33 :
    refinedDecayEnergyBlock 201729 414499171077 4096 =
      (1740104067221839757805407736, 339363218489) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
