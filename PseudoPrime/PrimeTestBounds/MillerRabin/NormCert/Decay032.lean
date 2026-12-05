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
    refinedDecayEnergyBlock 197633 506270430830 512 =
      (384023988929070583317869258, 493770569360) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 198145 493770569360 512 =
      (365294917982320026102954074, 481579330564) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 197633 506270430830 1024 =
      (749318906911390609420823332, 481579330564) :=
  refined_decay_energy_join (i := 197633) (m := 512) (n := 512)
    (a := 506270430830) (b := 493770569360) (c := 481579330564)
    (x := 384023988929070583317869258) (y := 365294917982320026102954074)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 198657 481579330564 512 =
      (347479274608296732068120598, 469689094526) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 197633 506270430830 1536 =
      (1096798181519687341488943930, 469689094526) :=
  refined_decay_energy_join (i := 197633) (m := 1024) (n := 512)
    (a := 506270430830) (b := 481579330564) (c := 469689094526)
    (x := 749318906911390609420823332) (y := 347479274608296732068120598)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 199169 469689094526 512 =
      (330532510415652181359553539, 458092429465) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 197633 506270430830 2048 =
      (1427330691935339522848497469, 458092429465) :=
  refined_decay_energy_join (i := 197633) (m := 1536) (n := 512)
    (a := 506270430830) (b := 469689094526) (c := 458092429465)
    (x := 1096798181519687341488943930) (y := 330532510415652181359553539)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 199681 458092429465 512 =
      (314412249661846527602489276, 446782087080) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 197633 506270430830 2560 =
      (1741742941597186050450986745, 446782087080) :=
  refined_decay_energy_join (i := 197633) (m := 2048) (n := 512)
    (a := 506270430830) (b := 458092429465) (c := 446782087080)
    (x := 1427330691935339522848497469) (y := 314412249661846527602489276)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 200193 446782087080 512 =
      (299078183291681298537685604, 435750998038) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 197633 506270430830 3072 =
      (2040821124888867348988672349, 435750998038) :=
  refined_decay_energy_join (i := 197633) (m := 2560) (n := 512)
    (a := 506270430830) (b := 446782087080) (c := 435750998038)
    (x := 1741742941597186050450986745) (y := 299078183291681298537685604)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 200705 435750998038 512 =
      (284491968164764277549433034, 424992267558) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 197633 506270430830 3584 =
      (2325313093053631626538105383, 424992267558) :=
  refined_decay_energy_join (i := 197633) (m := 3072) (n := 512)
    (a := 506270430830) (b := 435750998038) (c := 424992267558)
    (x := 2040821124888867348988672349) (y := 284491968164764277549433034)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 201217 424992267558 512 =
      (270617131140528882835669607, 414499171077) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 197633 506270430830 4096 =
      (2595930224194160509373774990, 414499171077) :=
  refined_decay_energy_join (i := 197633) (m := 3584) (n := 512)
    (a := 506270430830) (b := 424992267558) (c := 414499171077)
    (x := 2325313093053631626538105383) (y := 270617131140528882835669607)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_32 :
    refinedDecayEnergyBlock 197633 506270430830 4096 =
      (2595930224194160509373774990, 414499171077) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
