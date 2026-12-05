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
    refinedDecayEnergyBlock 160769 3062757629383 512 =
      (14054599989648913380376139640, 2987137874060) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 161281 2987137874060 512 =
      (13369149059617001524241896310, 2913385177163) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 160769 3062757629383 1024 =
      (27423749049265914904618035950, 2913385177163) :=
  refined_decay_energy_join (i := 160769) (m := 512) (n := 512)
    (a := 3062757629383) (b := 2987137874060) (c := 2913385177163)
    (x := 14054599989648913380376139640) (y := 13369149059617001524241896310)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 161793 2913385177163 512 =
      (12717127965990574643985705299, 2841453440830) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 160769 3062757629383 1536 =
      (40140877015256489548603741249, 2841453440830) :=
  refined_decay_energy_join (i := 160769) (m := 1024) (n := 512)
    (a := 3062757629383) (b := 2913385177163) (c := 2841453440830)
    (x := 27423749049265914904618035950) (y := 12717127965990574643985705299)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 162305 2841453440830 512 =
      (12096906316247324171726582851, 2771297705389) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 160769 3062757629383 2048 =
      (52237783331503813720330324100, 2771297705389) :=
  refined_decay_energy_join (i := 160769) (m := 1536) (n := 512)
    (a := 3062757629383) (b := 2841453440830) (c := 2771297705389)
    (x := 40140877015256489548603741249) (y := 12096906316247324171726582851)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 162817 2771297705389 512 =
      (11506933233317841231373758170, 2702874121237) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 160769 3062757629383 2560 =
      (63744716564821654951704082270, 2702874121237) :=
  refined_decay_energy_join (i := 160769) (m := 2048) (n := 512)
    (a := 3062757629383) (b := 2771297705389) (c := 2702874121237)
    (x := 52237783331503813720330324100) (y := 11506933233317841231373758170)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 163329 2702874121237 512 =
      (10945733477217930135668484947, 2636139921398) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 160769 3062757629383 3072 =
      (74690450042039585087372567217, 2636139921398) :=
  refined_decay_energy_join (i := 160769) (m := 2560) (n := 512)
    (a := 3062757629383) (b := 2702874121237) (c := 2636139921398)
    (x := 63744716564821654951704082270) (y := 10945733477217930135668484947)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 163841 2636139921398 512 =
      (10411903756166222630012420465, 2571053394821) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 160769 3062757629383 3584 =
      (85102353798205807717384987682, 2571053394821) :=
  refined_decay_energy_join (i := 160769) (m := 3072) (n := 512)
    (a := 3062757629383) (b := 2636139921398) (c := 2571053394821)
    (x := 74690450042039585087372567217) (y := 10411903756166222630012420465)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 164353 2571053394821 512 =
      (9904109217828678783576129024, 2507573860310) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 160769 3062757629383 4096 =
      (95006463016034486500961116706, 2507573860310) :=
  refined_decay_energy_join (i := 160769) (m := 3584) (n := 512)
    (a := 3062757629383) (b := 2571053394821) (c := 2507573860310)
    (x := 85102353798205807717384987682) (y := 9904109217828678783576129024)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_23 :
    refinedDecayEnergyBlock 160769 3062757629383 4096 =
      (95006463016034486500961116706, 2507573860310) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
