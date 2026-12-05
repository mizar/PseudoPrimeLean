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
    refinedDecayEnergyBlock 238593 68516252112 512 =
      (7033644697685113084373346, 66824579819) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 239105 66824579819 512 =
      (6690609798286431585512456, 65174675065) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 238593 68516252112 1024 =
      (13724254495971544669885802, 65174675065) :=
  refined_decay_energy_join (i := 238593) (m := 512) (n := 512)
    (a := 68516252112) (b := 66824579819) (c := 65174675065)
    (x := 7033644697685113084373346) (y := 6690609798286431585512456)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 239617 65174675065 512 =
      (6364304907201477246954100, 63565506603) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 238593 68516252112 1536 =
      (20088559403173021916839902, 63565506603) :=
  refined_decay_energy_join (i := 238593) (m := 1024) (n := 512)
    (a := 68516252112) (b := 65174675065) (c := 63565506603)
    (x := 13724254495971544669885802) (y := 6364304907201477246954100)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 240129 63565506603 512 =
      (6053914094677621475669001, 61996068656) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 238593 68516252112 2048 =
      (26142473497850643392508903, 61996068656) :=
  refined_decay_energy_join (i := 238593) (m := 1536) (n := 512)
    (a := 68516252112) (b := 63565506603) (c := 61996068656)
    (x := 20088559403173021916839902) (y := 6053914094677621475669001)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 240641 61996068656 512 =
      (5758661220933276621886623, 60465380270) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 238593 68516252112 2560 =
      (31901134718783920014395526, 60465380270) :=
  refined_decay_energy_join (i := 238593) (m := 2048) (n := 512)
    (a := 68516252112) (b := 61996068656) (c := 60465380270)
    (x := 26142473497850643392508903) (y := 5758661220933276621886623)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 241153 60465380270 512 =
      (5477807999626530777913599, 58972484711) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 238593 68516252112 3072 =
      (37378942718410450792309125, 58972484711) :=
  refined_decay_energy_join (i := 238593) (m := 2560) (n := 512)
    (a := 68516252112) (b := 60465380270) (c := 58972484711)
    (x := 31901134718783920014395526) (y := 5477807999626530777913599)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 241665 58972484711 512 =
      (5210652150320791433494342, 57516448876) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 238593 68516252112 3584 =
      (42589594868731242225803467, 57516448876) :=
  refined_decay_energy_join (i := 238593) (m := 3072) (n := 512)
    (a := 68516252112) (b := 58972484711) (c := 57516448876)
    (x := 37378942718410450792309125) (y := 5210652150320791433494342)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 242177 57516448876 512 =
      (4956525645688786648227265, 56096362690) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 238593 68516252112 4096 =
      (47546120514420028874030732, 56096362690) :=
  refined_decay_energy_join (i := 238593) (m := 3584) (n := 512)
    (a := 68516252112) (b := 57516448876) (c := 56096362690)
    (x := 42589594868731242225803467) (y := 4956525645688786648227265)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_42 :
    refinedDecayEnergyBlock 238593 68516252112 4096 =
      (47546120514420028874030732, 56096362690) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
