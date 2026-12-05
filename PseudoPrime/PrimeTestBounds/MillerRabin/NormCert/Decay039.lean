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
    refinedDecayEnergyBlock 226305 124844751122 512 =
      (23352522795486642602513980, 121762323233) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 226817 121762323233 512 =
      (22213606819768368257545535, 118756000766) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 226305 124844751122 1024 =
      (45566129615255010860059515, 118756000766) :=
  refined_decay_energy_join (i := 226305) (m := 512) (n := 512)
    (a := 124844751122) (b := 121762323233) (c := 118756000766)
    (x := 23352522795486642602513980) (y := 22213606819768368257545535)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 227329 118756000766 512 =
      (21130236431434990037465052, 115823904651) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 226305 124844751122 1536 =
      (66696366046690000897524567, 115823904651) :=
  refined_decay_energy_join (i := 226305) (m := 1024) (n := 512)
    (a := 124844751122) (b := 118756000766) (c := 115823904651)
    (x := 45566129615255010860059515) (y := 21130236431434990037465052)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 227841 115823904651 512 =
      (20099702639707205904649173, 112964202258) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 226305 124844751122 2048 =
      (86796068686397206802173740, 112964202258) :=
  refined_decay_energy_join (i := 226305) (m := 1536) (n := 512)
    (a := 124844751122) (b := 115823904651) (c := 112964202258)
    (x := 66696366046690000897524567) (y := 20099702639707205904649173)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 228353 112964202258 512 =
      (19119428574472867482796878, 110175106170) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 226305 124844751122 2560 =
      (105915497260870074284970618, 110175106170) :=
  refined_decay_energy_join (i := 226305) (m := 2048) (n := 512)
    (a := 124844751122) (b := 112964202258) (c := 110175106170)
    (x := 86796068686397206802173740) (y := 19119428574472867482796878)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 228865 110175106170 512 =
      (18186963040570225370573203, 107454873105) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 226305 124844751122 3072 =
      (124102460301440299655543821, 107454873105) :=
  refined_decay_energy_join (i := 226305) (m := 2560) (n := 512)
    (a := 124844751122) (b := 110175106170) (c := 107454873105)
    (x := 105915497260870074284970618) (y := 18186963040570225370573203)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 229377 107454873105 512 =
      (17299974382984257466451201, 104801802821) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 226305 124844751122 3584 =
      (141402434684424557121995022, 104801802821) :=
  refined_decay_energy_join (i := 226305) (m := 3072) (n := 512)
    (a := 124844751122) (b := 107454873105) (c := 104801802821)
    (x := 124102460301440299655543821) (y := 17299974382984257466451201)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 229889 104801802821 512 =
      (16456244674649601962751062, 102214237088) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 226305 124844751122 4096 =
      (157858679359074159084746084, 102214237088) :=
  refined_decay_energy_join (i := 226305) (m := 3584) (n := 512)
    (a := 124844751122) (b := 104801802821) (c := 102214237088)
    (x := 141402434684424557121995022) (y := 16456244674649601962751062)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_39 :
    refinedDecayEnergyBlock 226305 124844751122 4096 =
      (157858679359074159084746084, 102214237088) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
