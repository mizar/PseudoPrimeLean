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
    refinedDecayEnergyBlock 152577 4569097474785 512 =
      (31279087515703072807388298355, 4456286056150) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 153089 4456286056150 512 =
      (29753588416186611380091847837, 4346259961385) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 152577 4569097474785 1024 =
      (61032675931889684187480146192, 4346259961385) :=
  refined_decay_energy_join (i := 152577) (m := 512) (n := 512)
    (a := 4569097474785) (b := 4456286056150) (c := 4346259961385)
    (x := 31279087515703072807388298355) (y := 29753588416186611380091847837)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 153601 4346259961385 512 =
      (28302488785660639198047004571, 4238950420565) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 152577 4569097474785 1536 =
      (89335164717550323385527150763, 4238950420565) :=
  refined_decay_energy_join (i := 152577) (m := 1024) (n := 512)
    (a := 4569097474785) (b := 4346259961385) (c := 4238950420565)
    (x := 61032675931889684187480146192) (y := 28302488785660639198047004571)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 154113 4238950420565 512 =
      (26922160119314820437710712453, 4134290361753) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 152577 4569097474785 2048 =
      (116257324836865143823237863216, 4134290361753) :=
  refined_decay_energy_join (i := 152577) (m := 1536) (n := 512)
    (a := 4569097474785) (b := 4238950420565) (c := 4134290361753)
    (x := 89335164717550323385527150763) (y := 26922160119314820437710712453)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 154625 4134290361753 512 =
      (25609150876305503179350993206, 4032214369004) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 152577 4569097474785 2560 =
      (141866475713170647002588856422, 4032214369004) :=
  refined_decay_energy_join (i := 152577) (m := 2048) (n := 512)
    (a := 4569097474785) (b := 4134290361753) (c := 4032214369004)
    (x := 116257324836865143823237863216) (y := 25609150876305503179350993206)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 155137 4032214369004 512 =
      (24360177849831521676443091603, 3932658641488) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 152577 4569097474785 3072 =
      (166226653563002168679031948025, 3932658641488) :=
  refined_decay_energy_join (i := 152577) (m := 2560) (n := 512)
    (a := 4569097474785) (b := 4032214369004) (c := 3932658641488)
    (x := 141866475713170647002588856422) (y := 24360177849831521676443091603)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 155649 3932658641488 512 =
      (23172117956538029831451607776, 3835560953648) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 152577 4569097474785 3584 =
      (189398771519540198510483555801, 3835560953648) :=
  refined_decay_energy_join (i := 152577) (m := 3072) (n := 512)
    (a := 4569097474785) (b := 3932658641488) (c := 3835560953648)
    (x := 166226653563002168679031948025) (y := 23172117956538029831451607776)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 156161 3835560953648 512 =
      (22042000428120758536491168175, 3740860616275) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 152577 4569097474785 4096 =
      (211440771947660957046974723976, 3740860616275) :=
  refined_decay_energy_join (i := 152577) (m := 3584) (n := 512)
    (a := 4569097474785) (b := 3835560953648) (c := 3740860616275)
    (x := 189398771519540198510483555801) (y := 22042000428120758536491168175)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_21 :
    refinedDecayEnergyBlock 152577 4569097474785 4096 =
      (211440771947660957046974723976, 3740860616275) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
