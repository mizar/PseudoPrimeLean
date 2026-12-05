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
    refinedDecayEnergyBlock 111617 33761317576336 512 =
      (1707780314468688254205417904337, 32927747675171) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 112129 32927747675171 512 =
      (1624490885688807487566591747338, 32114758688200) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 111617 33761317576336 1024 =
      (3332271200157495741772009651675, 32114758688200) :=
  refined_decay_energy_join (i := 111617) (m := 512) (n := 512)
    (a := 33761317576336) (b := 32927747675171) (c := 32114758688200)
    (x := 1707780314468688254205417904337) (y := 1624490885688807487566591747338)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 112641 32114758688200 512 =
      (1545263530284725548188234982172, 31321842470831) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 111617 33761317576336 1536 =
      (4877534730442221289960244633847, 31321842470831) :=
  refined_decay_energy_join (i := 111617) (m := 1024) (n := 512)
    (a := 33761317576336) (b := 32114758688200) (c := 31321842470831)
    (x := 3332271200157495741772009651675) (y := 1545263530284725548188234982172)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 113153 31321842470831 512 =
      (1469900138600059912457919487294, 30548503424645) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 111617 33761317576336 2048 =
      (6347434869042281202418164121141, 30548503424645) :=
  refined_decay_energy_join (i := 111617) (m := 1536) (n := 512)
    (a := 33761317576336) (b := 31321842470831) (c := 30548503424645)
    (x := 4877534730442221289960244633847) (y := 1469900138600059912457919487294)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 113665 30548503424645 512 =
      (1398212262899946372838509081285, 29794258187537) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 111617 33761317576336 2560 =
      (7745647131942227575256673202426, 29794258187537) :=
  refined_decay_energy_join (i := 111617) (m := 2048) (n := 512)
    (a := 33761317576336) (b := 30548503424645) (c := 29794258187537)
    (x := 6347434869042281202418164121141) (y := 1398212262899946372838509081285)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 114177 29794258187537 512 =
      (1330020646154394299825325629105, 29058635331687) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 111617 33761317576336 3072 =
      (9075667778096621875081998831531, 29058635331687) :=
  refined_decay_energy_join (i := 111617) (m := 2560) (n := 512)
    (a := 33761317576336) (b := 29794258187537) (c := 29058635331687)
    (x := 7745647131942227575256673202426) (y := 1330020646154394299825325629105)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 114689 29058635331687 512 =
      (1265154773802557662192229509216, 28341175068862) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 111617 33761317576336 3584 =
      (10340822551899179537274228340747, 28341175068862) :=
  refined_decay_energy_join (i := 111617) (m := 3072) (n := 512)
    (a := 33761317576336) (b := 29058635331687) (c := 28341175068862)
    (x := 9075667778096621875081998831531) (y := 1265154773802557662192229509216)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 115201 28341175068862 512 =
      (1203452447375937079760443134789, 27641428963045) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 111617 33761317576336 4096 =
      (11544274999275116617034671475536, 27641428963045) :=
  refined_decay_energy_join (i := 111617) (m := 3584) (n := 512)
    (a := 33761317576336) (b := 28341175068862) (c := 27641428963045)
    (x := 10340822551899179537274228340747) (y := 1203452447375937079760443134789)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_11 :
    refinedDecayEnergyBlock 111617 33761317576336 4096 =
      (11544274999275116617034671475536, 27641428963045) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
