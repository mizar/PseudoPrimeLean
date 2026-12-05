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
    refinedDecayEnergyBlock 214017 227481968218 512 =
      (77533106169025376061439898, 221865418410) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 214529 221865418410 512 =
      (73751771959954835938240097, 216387541705) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 214017 227481968218 1024 =
      (151284878128980211999679995, 216387541705) :=
  refined_decay_energy_join (i := 214017) (m := 512) (n := 512)
    (a := 227481968218) (b := 221865418410) (c := 216387541705)
    (x := 77533106169025376061439898) (y := 73751771959954835938240097)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 215041 216387541705 512 =
      (70154855597190785472154595, 211044914272) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 214017 227481968218 1536 =
      (221439733726170997471834590, 211044914272) :=
  refined_decay_energy_join (i := 214017) (m := 1024) (n := 512)
    (a := 227481968218) (b := 216387541705) (c := 211044914272)
    (x := 151284878128980211999679995) (y := 70154855597190785472154595)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 215553 211044914272 512 =
      (66733362916812661872830338, 205834196774) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 214017 227481968218 2048 =
      (288173096642983659344664928, 205834196774) :=
  refined_decay_energy_join (i := 214017) (m := 1536) (n := 512)
    (a := 227481968218) (b := 211044914272) (c := 205834196774)
    (x := 221439733726170997471834590) (y := 66733362916812661872830338)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 216065 205834196774 512 =
      (63478738401963560441681964, 200752132343) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 214017 227481968218 2560 =
      (351651835044947219786346892, 200752132343) :=
  refined_decay_energy_join (i := 214017) (m := 2048) (n := 512)
    (a := 227481968218) (b := 205834196774) (c := 200752132343)
    (x := 288173096642983659344664928) (y := 63478738401963560441681964)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 216577 200752132343 512 =
      (60382843796234115124787497, 195795544537) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 214017 227481968218 3072 =
      (412034678841181334911134389, 195795544537) :=
  refined_decay_energy_join (i := 214017) (m := 2560) (n := 512)
    (a := 227481968218) (b := 200752132343) (c := 195795544537)
    (x := 351651835044947219786346892) (y := 60382843796234115124787497)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 217089 195795544537 512 =
      (57437937753827844494680412, 190961335305) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 214017 227481968218 3584 =
      (469472616595009179405814801, 190961335305) :=
  refined_decay_energy_join (i := 214017) (m := 3072) (n := 512)
    (a := 227481968218) (b := 195795544537) (c := 190961335305)
    (x := 412034678841181334911134389) (y := 57437937753827844494680412)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 217601 190961335305 512 =
      (54636656466631161381055960, 186246483132) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 214017 227481968218 4096 =
      (524109273061640340786870761, 186246483132) :=
  refined_decay_energy_join (i := 214017) (m := 3584) (n := 512)
    (a := 227481968218) (b := 190961335305) (c := 186246483132)
    (x := 469472616595009179405814801) (y := 54636656466631161381055960)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_36 :
    refinedDecayEnergyBlock 214017 227481968218 4096 =
      (524109273061640340786870761, 186246483132) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
