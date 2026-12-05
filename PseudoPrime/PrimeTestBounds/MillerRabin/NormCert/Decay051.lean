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
    refinedDecayEnergyBlock 275457 11325660344 512 =
      (192185357120939822614049, 11046028797) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 275969 11046028797 512 =
      (182812366713194617447228, 10773301374) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 275457 11325660344 1024 =
      (374997723834134440061277, 10773301374) :=
  refined_decay_energy_join (i := 275457) (m := 512) (n := 512)
    (a := 11325660344) (b := 11046028797) (c := 10773301374)
    (x := 192185357120939822614049) (y := 182812366713194617447228)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 276481 10773301374 512 =
      (173896502435250330463596, 10507307619) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 275457 11325660344 1536 =
      (548894226269384770524873, 10507307619) :=
  refined_decay_energy_join (i := 275457) (m := 1024) (n := 512)
    (a := 11325660344) (b := 10773301374) (c := 10507307619)
    (x := 374997723834134440061277) (y := 173896502435250330463596)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 276993 10507307619 512 =
      (165415469611462836898824, 10247881260) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 275457 11325660344 2048 =
      (714309695880847607423697, 10247881260) :=
  refined_decay_energy_join (i := 275457) (m := 1536) (n := 512)
    (a := 11325660344) (b := 10507307619) (c := 10247881260)
    (x := 548894226269384770524873) (y := 165415469611462836898824)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 277505 10247881260 512 =
      (157348061911460841474675, 9994860166) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 275457 11325660344 2560 =
      (871657757792308448898372, 9994860166) :=
  refined_decay_energy_join (i := 275457) (m := 2048) (n := 512)
    (a := 11325660344) (b := 10247881260) (c := 9994860166)
    (x := 714309695880847607423697) (y := 157348061911460841474675)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 278017 9994860166 512 =
      (149674106360823623946059, 9748086190) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 275457 11325660344 3072 =
      (1021331864153132072844431, 9748086190) :=
  refined_decay_energy_join (i := 275457) (m := 2560) (n := 512)
    (a := 11325660344) (b := 9994860166) (c := 9748086190)
    (x := 871657757792308448898372) (y := 149674106360823623946059)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 278529 9748086190 512 =
      (142374413829786617554202, 9507405072) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 275457 11325660344 3584 =
      (1163706277982918690398633, 9507405072) :=
  refined_decay_energy_join (i := 275457) (m := 3072) (n := 512)
    (a := 11325660344) (b := 9748086190) (c := 9507405072)
    (x := 1021331864153132072844431) (y := 142374413829786617554202)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 279041 9507405072 512 =
      (135430731652604560147422, 9272666408) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 275457 11325660344 4096 =
      (1299137009635523250546055, 9272666408) :=
  refined_decay_energy_join (i := 275457) (m := 3584) (n := 512)
    (a := 11325660344) (b := 9507405072) (c := 9272666408)
    (x := 1163706277982918690398633) (y := 135430731652604560147422)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_51 :
    refinedDecayEnergyBlock 275457 11325660344 4096 =
      (1299137009635523250546055, 9272666408) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
