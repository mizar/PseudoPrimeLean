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
    refinedDecayEnergyBlock 259073 25205720539 512 =
      (951900296740770808710249, 24583389075) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 259585 24583389075 512 =
      (905475571967875519643477, 23976423042) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 259073 25205720539 1024 =
      (1857375868708646328353726, 23976423042) :=
  refined_decay_energy_join (i := 259073) (m := 512) (n := 512)
    (a := 25205720539) (b := 24583389075) (c := 23976423042)
    (x := 951900296740770808710249) (y := 905475571967875519643477)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 260097 23976423042 512 =
      (861315007319686592686276, 23384443052) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 259073 25205720539 1536 =
      (2718690876028332921040002, 23384443052) :=
  refined_decay_energy_join (i := 259073) (m := 1024) (n := 512)
    (a := 25205720539) (b := 23976423042) (c := 23384443052)
    (x := 1857375868708646328353726) (y := 861315007319686592686276)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 260609 23384443052 512 =
      (819308178895958875157408, 22807079098) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 259073 25205720539 2048 =
      (3537999054924291796197410, 22807079098) :=
  refined_decay_energy_join (i := 259073) (m := 1536) (n := 512)
    (a := 25205720539) (b := 23384443052) (c := 22807079098)
    (x := 2718690876028332921040002) (y := 819308178895958875157408)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 261121 22807079098 512 =
      (779350048066769730009011, 22243970320) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 259073 25205720539 2560 =
      (4317349102991061526206421, 22243970320) :=
  refined_decay_energy_join (i := 259073) (m := 2048) (n := 512)
    (a := 25205720539) (b := 22807079098) (c := 22243970320)
    (x := 3537999054924291796197410) (y := 779350048066769730009011)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 261633 22243970320 512 =
      (741340697772450885754213, 21694764728) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 259073 25205720539 3072 =
      (5058689800763512411960634, 21694764728) :=
  refined_decay_energy_join (i := 259073) (m := 2560) (n := 512)
    (a := 25205720539) (b := 22243970320) (c := 21694764728)
    (x := 4317349102991061526206421) (y := 741340697772450885754213)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 262145 21694764728 512 =
      (705185085116576055953630, 21159119080) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 259073 25205720539 3584 =
      (5763874885880088467914264, 21159119080) :=
  refined_decay_energy_join (i := 259073) (m := 3072) (n := 512)
    (a := 25205720539) (b := 21694764728) (c := 21159119080)
    (x := 5058689800763512411960634) (y := 705185085116576055953630)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 262657 21159119080 512 =
      (670792802830762904824822, 20636698568) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 259073 25205720539 4096 =
      (6434667688710851372739086, 20636698568) :=
  refined_decay_energy_join (i := 259073) (m := 3584) (n := 512)
    (a := 25205720539) (b := 21159119080) (c := 20636698568)
    (x := 5763874885880088467914264) (y := 670792802830762904824822)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_47 :
    refinedDecayEnergyBlock 259073 25205720539 4096 =
      (6434667688710851372739086, 20636698568) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
