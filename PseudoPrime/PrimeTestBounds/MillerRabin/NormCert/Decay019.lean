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
    refinedDecayEnergyBlock 144385 6816292459387 512 =
      (69612889483879216701771887601, 6647997598891) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 144897 6647997598891 512 =
      (66217828800938328506153278152, 6483857953306) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 144385 6816292459387 1024 =
      (135830718284817545207925165753, 6483857953306) :=
  refined_decay_energy_join (i := 144385) (m := 512) (n := 512)
    (a := 6816292459387) (b := 6647997598891) (c := 6483857953306)
    (x := 69612889483879216701771887601) (y := 66217828800938328506153278152)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 145409 6483857953306 512 =
      (62988347181420430300970590223, 6323770930013) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 144385 6816292459387 1536 =
      (198819065466237975508895755976, 6323770930013) :=
  refined_decay_energy_join (i := 144385) (m := 1024) (n := 512)
    (a := 6816292459387) (b := 6483857953306) (c := 6323770930013)
    (x := 135830718284817545207925165753) (y := 62988347181420430300970590223)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 145921 6323770930013 512 =
      (59916369239195978872679627398, 6167636469418) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 144385 6816292459387 2048 =
      (258735434705433954381575383374, 6167636469418) :=
  refined_decay_energy_join (i := 144385) (m := 1536) (n := 512)
    (a := 6816292459387) (b := 6323770930013) (c := 6167636469418)
    (x := 198819065466237975508895755976) (y := 59916369239195978872679627398)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 146433 6167636469418 512 =
      (56994213429018250312677869907, 6015356982372) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 144385 6816292459387 2560 =
      (315729648134452204694253253281, 6015356982372) :=
  refined_decay_energy_join (i := 144385) (m := 2048) (n := 512)
    (a := 6816292459387) (b := 6167636469418) (c := 6015356982372)
    (x := 258735434705433954381575383374) (y := 56994213429018250312677869907)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 146945 6015356982372 512 =
      (54214572839324887872981528043, 5866837289266) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 144385 6816292459387 3072 =
      (369944220973777092567234781324, 5866837289266) :=
  refined_decay_energy_join (i := 144385) (m := 2560) (n := 512)
    (a := 6816292459387) (b := 6015356982372) (c := 5866837289266)
    (x := 315729648134452204694253253281) (y := 54214572839324887872981528043)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 147457 5866837289266 512 =
      (51570496920873173897183790502, 5721984560449) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 144385 6816292459387 3584 =
      (421514717894650266464418571826, 5721984560449) :=
  refined_decay_energy_join (i := 144385) (m := 3072) (n := 512)
    (a := 6816292459387) (b := 5866837289266) (c := 5721984560449)
    (x := 369944220973777092567234781324) (y := 51570496920873173897183790502)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 147969 5721984560449 512 =
      (49055374106798018216371030969, 5580708258247) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 144385 6816292459387 4096 =
      (470570092001448284680789602795, 5580708258247) :=
  refined_decay_energy_join (i := 144385) (m := 3584) (n := 512)
    (a := 6816292459387) (b := 5721984560449) (c := 5580708258247)
    (x := 421514717894650266464418571826) (y := 49055374106798018216371030969)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_19 :
    refinedDecayEnergyBlock 144385 6816292459387 4096 =
      (470570092001448284680789602795, 5580708258247) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
