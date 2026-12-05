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
    refinedDecayEnergyBlock 246785 45927817277 512 =
      (3160420287099523308872395, 44793855422) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 247297 44793855422 512 =
      (3006284770410583546092828, 43687891198) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 246785 45927817277 1024 =
      (6166705057510106854965223, 43687891198) :=
  refined_decay_energy_join (i := 246785) (m := 512) (n := 512)
    (a := 45927817277) (b := 44793855422) (c := 43687891198)
    (x := 3160420287099523308872395) (y := 3006284770410583546092828)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 247809 43687891198 512 =
      (2859666532262239198229210, 42609233314) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 246785 45927817277 1536 =
      (9026371589772346053194433, 42609233314) :=
  refined_decay_energy_join (i := 246785) (m := 1024) (n := 512)
    (a := 45927817277) (b := 43687891198) (c := 42609233314)
    (x := 6166705057510106854965223) (y := 2859666532262239198229210)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 248321 42609233314 512 =
      (2720198948537694727160267, 41557207590) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 246785 45927817277 2048 =
      (11746570538310040780354700, 41557207590) :=
  refined_decay_energy_join (i := 246785) (m := 1536) (n := 512)
    (a := 45927817277) (b := 42609233314) (c := 41557207590)
    (x := 9026371589772346053194433) (y := 2720198948537694727160267)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 248833 41557207590 512 =
      (2587533279973194627921528, 40531156472) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 246785 45927817277 2560 =
      (14334103818283235408276228, 40531156472) :=
  refined_decay_energy_join (i := 246785) (m := 2048) (n := 512)
    (a := 45927817277) (b := 41557207590) (c := 40531156472)
    (x := 11746570538310040780354700) (y := 2587533279973194627921528)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 249345 40531156472 512 =
      (2461337792086126786816431, 39530438649) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 246785 45927817277 3072 =
      (16795441610369362195092659, 39530438649) :=
  refined_decay_energy_join (i := 246785) (m := 2560) (n := 512)
    (a := 45927817277) (b := 40531156472) (c := 39530438649)
    (x := 14334103818283235408276228) (y := 2461337792086126786816431)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 249857 39530438649 512 =
      (2341296930193573894257287, 38554428631) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 246785 45927817277 3584 =
      (19136738540562936089349946, 38554428631) :=
  refined_decay_energy_join (i := 246785) (m := 3072) (n := 512)
    (a := 45927817277) (b := 39530438649) (c := 38554428631)
    (x := 16795441610369362195092659) (y := 2341296930193573894257287)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 250369 38554428631 512 =
      (2227110531132755757171956, 37602516389) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 246785 45927817277 4096 =
      (21363849071695691846521902, 37602516389) :=
  refined_decay_energy_join (i := 246785) (m := 3584) (n := 512)
    (a := 45927817277) (b := 38554428631) (c := 37602516389)
    (x := 19136738540562936089349946) (y := 2227110531132755757171956)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_44 :
    refinedDecayEnergyBlock 246785 45927817277 4096 =
      (21363849071695691846521902, 37602516389) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
