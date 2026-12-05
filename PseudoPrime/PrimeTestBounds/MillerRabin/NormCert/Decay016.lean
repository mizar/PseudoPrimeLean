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
    refinedDecayEnergyBlock 132097 12420094640711 512 =
      (231122932472087665996325331340, 12113441411355) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 132609 12113441411355 512 =
      (219850934042324317602460758891, 11814359477217) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 132097 12420094640711 1024 =
      (450973866514411983598786090231, 11814359477217) :=
  refined_decay_energy_join (i := 132097) (m := 512) (n := 512)
    (a := 12420094640711) (b := 12113441411355) (c := 11814359477217)
    (x := 231122932472087665996325331340) (y := 219850934042324317602460758891)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 133121 11814359477217 512 =
      (209128677463033514342767371866, 11522661902339) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 132097 12420094640711 1536 =
      (660102543977445497941553462097, 11522661902339) :=
  refined_decay_energy_join (i := 132097) (m := 1024) (n := 512)
    (a := 12420094640711) (b := 11814359477217) (c := 11522661902339)
    (x := 450973866514411983598786090231) (y := 209128677463033514342767371866)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 133633 11522661902339 512 =
      (198929351507767226813897650933, 11238166366241) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 132097 12420094640711 2048 =
      (859031895485212724755451113030, 11238166366241) :=
  refined_decay_energy_join (i := 132097) (m := 1536) (n := 512)
    (a := 12420094640711) (b := 11522661902339) (c := 11238166366241)
    (x := 660102543977445497941553462097) (y := 198929351507767226813897650933)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 134145 11238166366241 512 =
      (189227452548917847693496790292, 10960695049965) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 132097 12420094640711 2560 =
      (1048259348034130572448947903322, 10960695049965) :=
  refined_decay_energy_join (i := 132097) (m := 2048) (n := 512)
    (a := 12420094640711) (b := 11238166366241) (c := 10960695049965)
    (x := 859031895485212724755451113030) (y := 189227452548917847693496790292)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 134657 10960695049965 512 =
      (179998720786219585436643739746, 10690074524907) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 132097 12420094640711 3072 =
      (1228258068820350157885591643068, 10690074524907) :=
  refined_decay_energy_join (i := 132097) (m := 2560) (n := 512)
    (a := 12420094640711) (b := 10960695049965) (c := 10690074524907)
    (x := 1048259348034130572448947903322) (y := 179998720786219585436643739746)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 135169 10690074524907 512 =
      (171220079583020148047465115276, 10426135644417) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 132097 12420094640711 3584 =
      (1399478148403370305933056758344, 10426135644417) :=
  refined_decay_energy_join (i := 132097) (m := 3072) (n := 512)
    (a := 12420094640711) (b := 10690074524907) (c := 10426135644417)
    (x := 1228258068820350157885591643068) (y := 171220079583020148047465115276)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 135681 10426135644417 512 =
      (162869577762999516987353661045, 10168713438092) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 132097 12420094640711 4096 =
      (1562347726166369822920410419389, 10168713438092) :=
  refined_decay_energy_join (i := 132097) (m := 3584) (n := 512)
    (a := 12420094640711) (b := 10426135644417) (c := 10168713438092)
    (x := 1399478148403370305933056758344) (y := 162869577762999516987353661045)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_16 :
    refinedDecayEnergyBlock 132097 12420094640711 4096 =
      (1562347726166369822920410419389, 10168713438092) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
