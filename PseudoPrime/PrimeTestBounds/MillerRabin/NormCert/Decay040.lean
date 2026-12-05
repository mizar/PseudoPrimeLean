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
    refinedDecayEnergyBlock 230401 102214237088 512 =
      (15653664149348833034921183, 99690558572) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 230913 99690558572 512 =
      (14890225937611595457252164, 97229189908) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 230401 102214237088 1024 =
      (30543890086960428492173347, 97229189908) :=
  refined_decay_energy_join (i := 230401) (m := 512) (n := 512)
    (a := 102214237088) (b := 99690558572) (c := 97229189908)
    (x := 15653664149348833034921183) (y := 14890225937611595457252164)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 231425 97229189908 512 =
      (14164021047765880163262258, 94828592648) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 230401 102214237088 1536 =
      (44707911134726308655435605, 94828592648) :=
  refined_decay_energy_join (i := 230401) (m := 1024) (n := 512)
    (a := 102214237088) (b := 97229189908) (c := 94828592648)
    (x := 30543890086960428492173347) (y := 14164021047765880163262258)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 231937 94828592648 512 =
      (13473233589578780112849290, 92487266353) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 230401 102214237088 2048 =
      (58181144724305088768284895, 92487266353) :=
  refined_decay_energy_join (i := 230401) (m := 1536) (n := 512)
    (a := 102214237088) (b := 94828592648) (c := 92487266353)
    (x := 44707911134726308655435605) (y := 13473233589578780112849290)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 232449 92487266353 512 =
      (12816136232434556485130748, 90203747610) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 230401 102214237088 2560 =
      (70997280956739645253415643, 90203747610) :=
  refined_decay_energy_join (i := 230401) (m := 2048) (n := 512)
    (a := 102214237088) (b := 92487266353) (c := 90203747610)
    (x := 58181144724305088768284895) (y := 12816136232434556485130748)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 232961 90203747610 512 =
      (12191085894145048241227970, 87976609150) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 230401 102214237088 3072 =
      (83188366850884693494643613, 87976609150) :=
  refined_decay_energy_join (i := 230401) (m := 2560) (n := 512)
    (a := 102214237088) (b := 90203747610) (c := 87976609150)
    (x := 70997280956739645253415643) (y := 12191085894145048241227970)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 233473 87976609150 512 =
      (11596519617083874812765424, 85804458926) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 230401 102214237088 3584 =
      (94784886467968568307409037, 85804458926) :=
  refined_decay_energy_join (i := 230401) (m := 3072) (n := 512)
    (a := 102214237088) (b := 87976609150) (c := 85804458926)
    (x := 83188366850884693494643613) (y := 11596519617083874812765424)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 233985 85804458926 512 =
      (11030950683628906022969036, 83685939297) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 230401 102214237088 4096 =
      (105815837151597474330378073, 83685939297) :=
  refined_decay_energy_join (i := 230401) (m := 3584) (n := 512)
    (a := 102214237088) (b := 85804458926) (c := 83685939297)
    (x := 94784886467968568307409037) (y := 11030950683628906022969036)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_40 :
    refinedDecayEnergyBlock 230401 102214237088 4096 =
      (105815837151597474330378073, 83685939297) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
