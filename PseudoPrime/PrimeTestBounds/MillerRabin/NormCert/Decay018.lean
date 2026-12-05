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
    refinedDecayEnergyBlock 140289 8325438410677 512 =
      (103850227815117055319677586684, 8119882603874) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 140801 8119882603874 512 =
      (98785392438041064859036454165, 7919401988028) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 140289 8325438410677 1024 =
      (202635620253158120178714040849, 7919401988028) :=
  refined_decay_energy_join (i := 140289) (m := 512) (n := 512)
    (a := 8325438410677) (b := 8119882603874) (c := 7919401988028)
    (x := 103850227815117055319677586684) (y := 98785392438041064859036454165)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 141313 7919401988028 512 =
      (93967571996936732807566373820, 7723871256218) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 140289 8325438410677 1536 =
      (296603192250094852986280414669, 7723871256218) :=
  refined_decay_energy_join (i := 140289) (m := 1024) (n := 512)
    (a := 8325438410677) (b := 7919401988028) (c := 7723871256218)
    (x := 202635620253158120178714040849) (y := 93967571996936732807566373820)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 141825 7723871256218 512 =
      (89384719431303147028792727270, 7533168195379) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 140289 8325438410677 2048 =
      (385987911681398000015073141939, 7533168195379) :=
  refined_decay_energy_join (i := 140289) (m := 1536) (n := 512)
    (a := 8325438410677) (b := 7723871256218) (c := 7533168195379)
    (x := 296603192250094852986280414669) (y := 89384719431303147028792727270)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 142337 7533168195379 512 =
      (85025375222906309337336556506, 7347173609894) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 140289 8325438410677 2560 =
      (471013286904304309352409698445, 7347173609894) :=
  refined_decay_energy_join (i := 140289) (m := 2048) (n := 512)
    (a := 8325438410677) (b := 7533168195379) (c := 7347173609894)
    (x := 385987911681398000015073141939) (y := 85025375222906309337336556506)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 142849 7347173609894 512 =
      (80878638740362730530110002705, 7165771247077) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 140289 8325438410677 3072 =
      (551891925644667039882519701150, 7165771247077) :=
  refined_decay_energy_join (i := 140289) (m := 2560) (n := 512)
    (a := 8325438410677) (b := 7347173609894) (c := 7165771247077)
    (x := 471013286904304309352409698445) (y := 80878638740362730530110002705)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 143361 7165771247077 512 =
      (76934140982547467912635653019, 6988847724568) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 140289 8325438410677 3584 =
      (628826066627214507795155354169, 6988847724568) :=
  refined_decay_energy_join (i := 140289) (m := 3072) (n := 512)
    (a := 8325438410677) (b := 7165771247077) (c := 6988847724568)
    (x := 551891925644667039882519701150) (y := 76934140982547467912635653019)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 143873 6988847724568 512 =
      (73182018650470510046014587424, 6816292459387) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 140289 8325438410677 4096 =
      (702008085277685017841169941593, 6816292459387) :=
  refined_decay_energy_join (i := 140289) (m := 3584) (n := 512)
    (a := 8325438410677) (b := 6988847724568) (c := 6816292459387)
    (x := 628826066627214507795155354169) (y := 73182018650470510046014587424)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_18 :
    refinedDecayEnergyBlock 140289 8325438410677 4096 =
      (702008085277685017841169941593, 6816292459387) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
