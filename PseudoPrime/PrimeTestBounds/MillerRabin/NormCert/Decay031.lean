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
    refinedDecayEnergyBlock 193537 618360100619 512 =
      (572896471205931084686509163, 603092735325) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 194049 603092735325 512 =
      (544955980584429585847340716, 588202322628) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 193537 618360100619 1024 =
      (1117852451790360670533849879, 588202322628) :=
  refined_decay_energy_join (i := 193537) (m := 512) (n := 512)
    (a := 618360100619) (b := 603092735325) (c := 588202322628)
    (x := 572896471205931084686509163) (y := 544955980584429585847340716)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 194561 588202322628 512 =
      (518378163783986908495824991, 573679555528) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 193537 618360100619 1536 =
      (1636230615574347579029674870, 573679555528) :=
  refined_decay_energy_join (i := 193537) (m := 1024) (n := 512)
    (a := 618360100619) (b := 588202322628) (c := 573679555528)
    (x := 1117852451790360670533849879) (y := 518378163783986908495824991)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 195073 573679555528 512 =
      (493096562395504114572842463, 559515356833) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 193537 618360100619 2048 =
      (2129327177969851693602517333, 559515356833) :=
  refined_decay_energy_join (i := 193537) (m := 1536) (n := 512)
    (a := 618360100619) (b := 573679555528) (c := 559515356833)
    (x := 1636230615574347579029674870) (y := 493096562395504114572842463)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 195585 559515356833 512 =
      (469047959261652845669464109, 545700873451) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 193537 618360100619 2560 =
      (2598375137231504539271981442, 545700873451) :=
  refined_decay_energy_join (i := 193537) (m := 2048) (n := 512)
    (a := 618360100619) (b := 559515356833) (c := 545700873451)
    (x := 2129327177969851693602517333) (y := 469047959261652845669464109)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 196097 545700873451 512 =
      (446172220362562737897954941, 532227470887) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 193537 618360100619 3072 =
      (3044547357594067277169936383, 532227470887) :=
  refined_decay_energy_join (i := 193537) (m := 2560) (n := 512)
    (a := 618360100619) (b := 545700873451) (c := 532227470887)
    (x := 2598375137231504539271981442) (y := 446172220362562737897954941)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 196609 532227470887 512 =
      (424412144405501322938874332, 519086727803) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 193537 618360100619 3584 =
      (3468959501999568600108810715, 519086727803) :=
  refined_decay_energy_join (i := 193537) (m := 3072) (n := 512)
    (a := 618360100619) (b := 532227470887) (c := 519086727803)
    (x := 3044547357594067277169936383) (y := 424412144405501322938874332)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 197121 519086727803 512 =
      (403713319874363650718426811, 506270430830) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 193537 618360100619 4096 =
      (3872672821873932250827237526, 506270430830) :=
  refined_decay_energy_join (i := 193537) (m := 3584) (n := 512)
    (a := 618360100619) (b := 519086727803) (c := 506270430830)
    (x := 3468959501999568600108810715) (y := 403713319874363650718426811)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_31 :
    refinedDecayEnergyBlock 193537 618360100619 4096 =
      (3872672821873932250827237526, 506270430830) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
