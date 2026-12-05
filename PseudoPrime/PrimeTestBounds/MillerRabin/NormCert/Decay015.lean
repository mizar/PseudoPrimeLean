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
    refinedDecayEnergyBlock 128001 15169937851378 512 =
      (344794898880750203518436663796, 14795390751231) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 128513 14795390751231 512 =
      (327979053229927105416548215056, 14430091251941) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 128001 15169937851378 1024 =
      (672773952110677308934984878852, 14430091251941) :=
  refined_decay_energy_join (i := 128001) (m := 512) (n := 512)
    (a := 15169937851378) (b := 14795390751231) (c := 14430091251941)
    (x := 344794898880750203518436663796) (y := 327979053229927105416548215056)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 129025 14430091251941 512 =
      (311983326049187137249848046014, 14073811029417) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 128001 15169937851378 1536 =
      (984757278159864446184832924866, 14073811029417) :=
  refined_decay_energy_join (i := 128001) (m := 1024) (n := 512)
    (a := 15169937851378) (b := 14430091251941) (c := 14073811029417)
    (x := 672773952110677308934984878852) (y := 311983326049187137249848046014)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 129537 14073811029417 512 =
      (296767719688509467161659677973, 13726327396938) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 128001 15169937851378 2048 =
      (1281524997848373913346492602839, 13726327396938) :=
  refined_decay_energy_join (i := 128001) (m := 1536) (n := 512)
    (a := 15169937851378) (b := 14073811029417) (c := 13726327396938)
    (x := 984757278159864446184832924866) (y := 296767719688509467161659677973)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 130049 13726327396938 512 =
      (282294187206956026565378612427, 13387423165918) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 128001 15169937851378 2560 =
      (1563819185055329939911871215266, 13387423165918) :=
  refined_decay_energy_join (i := 128001) (m := 2048) (n := 512)
    (a := 15169937851378) (b := 13726327396938) (c := 13387423165918)
    (x := 1281524997848373913346492602839) (y := 282294187206956026565378612427)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 130561 13387423165918 512 =
      (268526537234164050210722907293, 13056886510173) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 128001 15169937851378 3072 =
      (1832345722289493990122594122559, 13056886510173) :=
  refined_decay_energy_join (i := 128001) (m := 2560) (n := 512)
    (a := 15169937851378) (b := 13387423165918) (c := 13056886510173)
    (x := 1563819185055329939911871215266) (y := 268526537234164050210722907293)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 131073 13056886510173 512 =
      (255430343473812043217916507734, 12734510833533) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 128001 15169937851378 3584 =
      (2087776065763306033340510630293, 12734510833533) :=
  refined_decay_energy_join (i := 128001) (m := 3072) (n := 512)
    (a := 15169937851378) (b := 13056886510173) (c := 12734510833533)
    (x := 1832345722289493990122594122559) (y := 255430343473812043217916507734)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 131585 12734510833533 512 =
      (242972858620112025104418669664, 12420094640711) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 128001 15169937851378 4096 =
      (2330748924383418058444929299957, 12420094640711) :=
  refined_decay_energy_join (i := 128001) (m := 3584) (n := 512)
    (a := 15169937851378) (b := 12734510833533) (c := 12420094640711)
    (x := 2087776065763306033340510630293) (y := 242972858620112025104418669664)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_15 :
    refinedDecayEnergyBlock 128001 15169937851378 4096 =
      (2330748924383418058444929299957, 12420094640711) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
