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
    refinedDecayEnergyBlock 70657 249464269644671 512 =
      (93241645907244703394138677306443, 243304974880147) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 71169 243304974880147 512 =
      (88694197174968402245810794752327, 237297753645232) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 70657 249464269644671 1024 =
      (181935843082213105639949472058770, 237297753645232) :=
  refined_decay_energy_join (i := 70657) (m := 512) (n := 512)
    (a := 249464269644671) (b := 243304974880147) (c := 237297753645232)
    (x := 93241645907244703394138677306443) (y := 88694197174968402245810794752327)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 71681 237297753645232 512 =
      (84368530134454575885727376432669, 231438851231089) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 70657 249464269644671 1536 =
      (266304373216667681525676848491439, 231438851231089) :=
  refined_decay_energy_join (i := 70657) (m := 1024) (n := 512)
    (a := 249464269644671) (b := 237297753645232) (c := 231438851231089)
    (x := 181935843082213105639949472058770) (y := 84368530134454575885727376432669)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 72193 231438851231089 512 =
      (80253828364967074405029442565490, 225724605633011) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 70657 249464269644671 2048 =
      (346558201581634755930706291056929, 225724605633011) :=
  refined_decay_energy_join (i := 70657) (m := 1536) (n := 512)
    (a := 249464269644671) (b := 231438851231089) (c := 225724605633011)
    (x := 266304373216667681525676848491439) (y := 80253828364967074405029442565490)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 72705 225724605633011 512 =
      (76339802968830233884210343091569, 220151445261470) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 70657 249464269644671 2560 =
      (422898004550464989814916634148498, 220151445261470) :=
  refined_decay_energy_join (i := 70657) (m := 2048) (n := 512)
    (a := 249464269644671) (b := 225724605633011) (c := 220151445261470)
    (x := 346558201581634755930706291056929) (y := 76339802968830233884210343091569)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 73217 220151445261470 512 =
      (72616666843813660318482658331210, 214715886709806) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 70657 249464269644671 3072 =
      (495514671394278650133399292479708, 214715886709806) :=
  refined_decay_energy_join (i := 70657) (m := 2560) (n := 512)
    (a := 249464269644671) (b := 220151445261470) (c := 214715886709806)
    (x := 422898004550464989814916634148498) (y := 72616666843813660318482658331210)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 73729 214715886709806 512 =
      (69075110210311627579035406467294, 209414532576977) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 70657 249464269644671 3584 =
      (564589781604590277712434698947002, 209414532576977) :=
  refined_decay_energy_join (i := 70657) (m := 3072) (n := 512)
    (a := 249464269644671) (b := 214715886709806) (c := 209414532576977)
    (x := 495514671394278650133399292479708) (y := 69075110210311627579035406467294)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 74241 209414532576977 512 =
      (65706277332021895973001702986281, 204244069344093) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 70657 249464269644671 4096 =
      (630296058936612173685436401933283, 204244069344093) :=
  refined_decay_energy_join (i := 70657) (m := 3584) (n := 512)
    (a := 249464269644671) (b := 209414532576977) (c := 204244069344093)
    (x := 564589781604590277712434698947002) (y := 65706277332021895973001702986281)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_1 :
    refinedDecayEnergyBlock 70657 249464269644671 4096 =
      (630296058936612173685436401933283, 204244069344093) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
