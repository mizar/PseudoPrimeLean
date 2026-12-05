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
    refinedDecayEnergyBlock 74753 204244069344093 512 =
      (62501744372003472874828130907114, 199201265303298) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 75265 199201265303298 512 =
      (59453498328680095596398531705072, 194282968537940) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 74753 204244069344093 1024 =
      (121955242700683568471226662612186, 194282968537940) :=
  refined_decay_energy_join (i := 74753) (m := 512) (n := 512)
    (a := 204244069344093) (b := 199201265303298) (c := 194282968537940)
    (x := 62501744372003472874828130907114) (y := 59453498328680095596398531705072)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 75777 194282968537940 512 =
      (56553916999188473186398202766626, 189486104952408) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 74753 204244069344093 1536 =
      (178509159699872041657624865378812, 189486104952408) :=
  refined_decay_energy_join (i := 74753) (m := 1024) (n := 512)
    (a := 204244069344093) (b := 194282968537940) (c := 189486104952408)
    (x := 121955242700683568471226662612186) (y := 56553916999188473186398202766626)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 76289 189486104952408 512 =
      (53795749919864760149403224415000, 184807676350798) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 74753 204244069344093 2048 =
      (232304909619736801807028089793812, 184807676350798) :=
  refined_decay_energy_join (i := 74753) (m := 1536) (n := 512)
    (a := 204244069344093) (b := 189486104952408) (c := 184807676350798)
    (x := 178509159699872041657624865378812) (y := 53795749919864760149403224415000)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 76801 184807676350798 512 =
      (51172100236347786656218792907355, 180244758562967) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 74753 204244069344093 2560 =
      (283477009856084588463246882701167, 180244758562967) :=
  refined_decay_energy_join (i := 74753) (m := 2048) (n := 512)
    (a := 204244069344093) (b := 184807676350798) (c := 180244758562967)
    (x := 232304909619736801807028089793812) (y := 51172100236347786656218792907355)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 77313 180244758562967 512 =
      (48676407457832905086427326400209, 175794499616743) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 74753 204244069344093 3072 =
      (332153417313917493549674209101376, 175794499616743) :=
  refined_decay_energy_join (i := 74753) (m := 2560) (n := 512)
    (a := 204244069344093) (b := 180244758562967) (c := 175794499616743)
    (x := 283477009856084588463246882701167) (y := 48676407457832905086427326400209)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 77825 175794499616743 512 =
      (46302431052416325348837621476735, 171454117955417) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 74753 204244069344093 3584 =
      (378455848366333818898511830578111, 171454117955417) :=
  refined_decay_energy_join (i := 74753) (m := 3072) (n := 512)
    (a := 204244069344093) (b := 175794499616743) (c := 171454117955417)
    (x := 332153417313917493549674209101376) (y := 46302431052416325348837621476735)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 78337 171454117955417 512 =
      (44044234842532248514545181128138, 167220900699152) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 74753 204244069344093 4096 =
      (422500083208866067413057011706249, 167220900699152) :=
  refined_decay_energy_join (i := 74753) (m := 3584) (n := 512)
    (a := 204244069344093) (b := 171454117955417) (c := 167220900699152)
    (x := 378455848366333818898511830578111) (y := 44044234842532248514545181128138)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_2 :
    refinedDecayEnergyBlock 74753 204244069344093 4096 =
      (422500083208866067413057011706249, 167220900699152) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
