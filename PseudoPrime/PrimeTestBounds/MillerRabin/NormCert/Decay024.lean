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
    refinedDecayEnergyBlock 164865 2507573860310 512 =
      (9421080111417537473471192772, 2445661641092) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 165377 2445661641092 512 =
      (8961608612414051306804714132, 2385278040006) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 164865 2507573860310 1024 =
      (18382688723831588780275906904, 2385278040006) :=
  refined_decay_energy_join (i := 164865) (m := 512) (n := 512)
    (a := 2507573860310) (b := 2445661641092) (c := 2385278040006)
    (x := 9421080111417537473471192772) (y := 8961608612414051306804714132)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 165889 2385278040006 512 =
      (8524545802921286088865623376, 2326385315355) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 164865 2507573860310 1536 =
      (26907234526752874869141530280, 2326385315355) :=
  refined_decay_energy_join (i := 164865) (m := 1024) (n := 512)
    (a := 2507573860310) (b := 2385278040006) (c := 2326385315355)
    (x := 18382688723831588780275906904) (y := 8524545802921286088865623376)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 166401 2326385315355 512 =
      (8108798798191624621873670327, 2268946657256) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 164865 2507573860310 2048 =
      (35016033324944499491015200607, 2268946657256) :=
  refined_decay_energy_join (i := 164865) (m := 1536) (n := 512)
    (a := 2507573860310) (b := 2326385315355) (c := 2268946657256)
    (x := 26907234526752874869141530280) (y := 8108798798191624621873670327)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 166913 2268946657256 512 =
      (7713328014114158961028959249, 2212926164675) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 164865 2507573860310 2560 =
      (42729361339058658452044159856, 2212926164675) :=
  refined_decay_energy_join (i := 164865) (m := 2048) (n := 512)
    (a := 2507573860310) (b := 2268946657256) (c := 2212926164675)
    (x := 35016033324944499491015200607) (y := 7713328014114158961028959249)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 167425 2212926164675 512 =
      (7337144567839574134725876103, 2158288822994) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 164865 2507573860310 3072 =
      (50066505906898232586770035959, 2158288822994) :=
  refined_decay_energy_join (i := 164865) (m := 2560) (n := 512)
    (a := 2507573860310) (b := 2212926164675) (c := 2158288822994)
    (x := 42729361339058658452044159856) (y := 7337144567839574134725876103)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 167937 2158288822994 512 =
      (6979307804695608672860142740, 2105000482071) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 164865 2507573860310 3584 =
      (57045813711593841259630178699, 2105000482071) :=
  refined_decay_energy_join (i := 164865) (m := 3072) (n := 512)
    (a := 2507573860310) (b := 2158288822994) (c := 2105000482071)
    (x := 50066505906898232586770035959) (y := 6979307804695608672860142740)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 168449 2105000482071 512 =
      (6638922946387866704969231879, 2053027834976) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 164865 2507573860310 4096 =
      (63684736657981707964599410578, 2053027834976) :=
  refined_decay_energy_join (i := 164865) (m := 3584) (n := 512)
    (a := 2507573860310) (b := 2105000482071) (c := 2053027834976)
    (x := 57045813711593841259630178699) (y := 6638922946387866704969231879)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_24 :
    refinedDecayEnergyBlock 164865 2507573860310 4096 =
      (63684736657981707964599410578, 2053027834976) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
