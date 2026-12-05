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
    refinedDecayEnergyBlock 271361 13833192732 512 =
      (286706860145599020460761, 13491649990) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 271873 13491649990 512 =
      (272724001832334516278665, 13158539970) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 271361 13833192732 1024 =
      (559430861977933536739426, 13158539970) :=
  refined_decay_energy_join (i := 271361) (m := 512) (n := 512)
    (a := 13833192732) (b := 13491649990) (c := 13158539970)
    (x := 286706860145599020460761) (y := 272724001832334516278665)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 272385 13158539970 512 =
      (259423095356165177489865, 12833654463) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 271361 13833192732 1536 =
      (818853957334098714229291, 12833654463) :=
  refined_decay_energy_join (i := 271361) (m := 1024) (n := 512)
    (a := 13833192732) (b := 13158539970) (c := 12833654463)
    (x := 559430861977933536739426) (y := 259423095356165177489865)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 272897 12833654463 512 =
      (246770881874597481665247, 12516790410) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 271361 13833192732 2048 =
      (1065624839208696195894538, 12516790410) :=
  refined_decay_energy_join (i := 271361) (m := 1536) (n := 512)
    (a := 13833192732) (b := 12833654463) (c := 12516790410)
    (x := 818853957334098714229291) (y := 246770881874597481665247)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 273409 12516790410 512 =
      (234735724090872637499951, 12207749758) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 271361 13833192732 2560 =
      (1300360563299568833394489, 12207749758) :=
  refined_decay_energy_join (i := 271361) (m := 2048) (n := 512)
    (a := 13833192732) (b := 12516790410) (c := 12207749758)
    (x := 1065624839208696195894538) (y := 234735724090872637499951)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 273921 12207749758 512 =
      (223287528041069114635214, 11906339350) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 271361 13833192732 3072 =
      (1523648091340637948029703, 11906339350) :=
  refined_decay_energy_join (i := 271361) (m := 2560) (n := 512)
    (a := 13833192732) (b := 12207749758) (c := 11906339350)
    (x := 1300360563299568833394489) (y := 223287528041069114635214)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 274433 11906339350 512 =
      (212397667004159868467703, 11612370791) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 271361 13833192732 3584 =
      (1736045758344797816497406, 11612370791) :=
  refined_decay_energy_join (i := 271361) (m := 3072) (n := 512)
    (a := 13833192732) (b := 11906339350) (c := 11612370791)
    (x := 1523648091340637948029703) (y := 212397667004159868467703)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 274945 11612370791 512 =
      (202038910823731119582363, 11325660344) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 271361 13833192732 4096 =
      (1938084669168528936079769, 11325660344) :=
  refined_decay_energy_join (i := 271361) (m := 3584) (n := 512)
    (a := 13833192732) (b := 11612370791) (c := 11325660344)
    (x := 1736045758344797816497406) (y := 202038910823731119582363)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_50 :
    refinedDecayEnergyBlock 271361 13833192732 4096 =
      (1938084669168528936079769, 11325660344) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
