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
    refinedDecayEnergyBlock 279553 9272666408 512 =
      (128825696618103470819863, 9043723444) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 280065 9043723444 512 =
      (122542793114489838851920, 8820433111) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 279553 9272666408 1024 =
      (251368489732593309671783, 8820433111) :=
  refined_decay_energy_join (i := 279553) (m := 512) (n := 512)
    (a := 9272666408) (b := 9043723444) (c := 8820433111)
    (x := 128825696618103470819863) (y := 122542793114489838851920)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 280577 8820433111 512 =
      (116566310759788550958091, 8602655855) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 279553 9272666408 1536 =
      (367934800492381860629874, 8602655855) :=
  refined_decay_energy_join (i := 279553) (m := 1024) (n := 512)
    (a := 9272666408) (b := 8820433111) (c := 8602655855)
    (x := 251368489732593309671783) (y := 116566310759788550958091)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 281089 8602655855 512 =
      (110881304876393880369117, 8390255526) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 279553 9272666408 2048 =
      (478816105368775740998991, 8390255526) :=
  refined_decay_energy_join (i := 279553) (m := 1536) (n := 512)
    (a := 9272666408) (b := 8602655855) (c := 8390255526)
    (x := 367934800492381860629874) (y := 110881304876393880369117)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 281601 8390255526 512 =
      (105473559844443439679417, 8183099384) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 279553 9272666408 2560 =
      (584289665213219180678408, 8183099384) :=
  refined_decay_energy_join (i := 279553) (m := 2048) (n := 512)
    (a := 9272666408) (b := 8390255526) (c := 8183099384)
    (x := 478816105368775740998991) (y := 105473559844443439679417)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 282113 8183099384 512 =
      (100329553606894854239703, 7981057935) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 279553 9272666408 3072 =
      (684619218820114034918111, 7981057935) :=
  refined_decay_energy_join (i := 279553) (m := 2560) (n := 512)
    (a := 9272666408) (b := 8183099384) (c := 7981057935)
    (x := 584289665213219180678408) (y := 100329553606894854239703)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 282625 7981057935 512 =
      (95436423692470751287065, 7784004920) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 279553 9272666408 3584 =
      (780055642512584786205176, 7784004920) :=
  refined_decay_energy_join (i := 279553) (m := 3072) (n := 512)
    (a := 9272666408) (b := 7981057935) (c := 7784004920)
    (x := 684619218820114034918111) (y := 95436423692470751287065)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 283137 7784004920 512 =
      (90781934429575482038421, 7591817158) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 279553 9272666408 4096 =
      (870837576942160268243597, 7591817158) :=
  refined_decay_energy_join (i := 279553) (m := 3584) (n := 512)
    (a := 9272666408) (b := 7784004920) (c := 7591817158)
    (x := 780055642512584786205176) (y := 90781934429575482038421)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_52 :
    refinedDecayEnergyBlock 279553 9272666408 4096 =
      (870837576942160268243597, 7591817158) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
