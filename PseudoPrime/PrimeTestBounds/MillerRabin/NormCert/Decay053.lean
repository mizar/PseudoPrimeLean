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
    refinedDecayEnergyBlock 283649 7591817158 512 =
      (86354447083347177566132, 7404374516) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 284161 7404374516 512 =
      (82142891091835416306543, 7221559864) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 283649 7591817158 1024 =
      (168497338175182593872675, 7221559864) :=
  refined_decay_energy_join (i := 283649) (m := 512) (n := 512)
    (a := 7591817158) (b := 7404374516) (c := 7221559864)
    (x := 86354447083347177566132) (y := 82142891091835416306543)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 284673 7221559864 512 =
      (78136735087114574811516, 7043258916) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 283649 7591817158 1536 =
      (246634073262297168684191, 7043258916) :=
  refined_decay_energy_join (i := 283649) (m := 1024) (n := 512)
    (a := 7591817158) (b := 7221559864) (c := 7043258916)
    (x := 168497338175182593872675) (y := 78136735087114574811516)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 285185 7043258916 512 =
      (74325961566882950867826, 6869360238) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 283649 7591817158 2048 =
      (320960034829180119552017, 6869360238) :=
  refined_decay_energy_join (i := 283649) (m := 1536) (n := 512)
    (a := 7591817158) (b := 7043258916) (c := 6869360238)
    (x := 246634073262297168684191) (y := 74325961566882950867826)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 285697 6869360238 512 =
      (70701041688082885473559, 6699755137) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 283649 7591817158 2560 =
      (391661076517263005025576, 6699755137) :=
  refined_decay_energy_join (i := 283649) (m := 2048) (n := 512)
    (a := 7591817158) (b := 6869360238) (c := 6699755137)
    (x := 320960034829180119552017) (y := 70701041688082885473559)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 286209 6699755137 512 =
      (67252911323124839227893, 6534337592) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 283649 7591817158 3072 =
      (458913987840387844253469, 6534337592) :=
  refined_decay_energy_join (i := 283649) (m := 2560) (n := 512)
    (a := 7591817158) (b := 6699755137) (c := 6534337592)
    (x := 391661076517263005025576) (y := 67252911323124839227893)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 286721 6534337592 512 =
      (63972948052055208209419, 6373004216) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 283649 7591817158 3584 =
      (522886935892443052462888, 6373004216) :=
  refined_decay_energy_join (i := 283649) (m := 3072) (n := 512)
    (a := 7591817158) (b := 6534337592) (c := 6373004216)
    (x := 458913987840387844253469) (y := 63972948052055208209419)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 287233 6373004216 512 =
      (60852950504266662270404, 6215654177) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 283649 7591817158 4096 =
      (583739886396709714733292, 6215654177) :=
  refined_decay_energy_join (i := 283649) (m := 3584) (n := 512)
    (a := 7591817158) (b := 6373004216) (c := 6215654177)
    (x := 522886935892443052462888) (y := 60852950504266662270404)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_53 :
    refinedDecayEnergyBlock 283649 7591817158 4096 =
      (583739886396709714733292, 6215654177) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
