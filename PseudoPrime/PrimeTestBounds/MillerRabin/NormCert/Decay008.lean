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
    refinedDecayEnergyBlock 99329 61517131489120 512 =
      (5670030323733363449243519016507, 59998268100586) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 99841 59998268100586 512 =
      (5393499681692031513108759704799, 58516905582749) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 99329 61517131489120 1024 =
      (11063530005425394962352278721306, 58516905582749) :=
  refined_decay_energy_join (i := 99329) (m := 512) (n := 512)
    (a := 61517131489120) (b := 59998268100586) (c := 58516905582749)
    (x := 5670030323733363449243519016507) (y := 5393499681692031513108759704799)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 100353 58516905582749 512 =
      (5130455598211170280277022354409, 57072118035805) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 99329 61517131489120 1536 =
      (16193985603636565242629301075715, 57072118035805) :=
  refined_decay_energy_join (i := 99329) (m := 1024) (n := 512)
    (a := 61517131489120) (b := 58516905582749) (c := 57072118035805)
    (x := 11063530005425394962352278721306) (y := 5130455598211170280277022354409)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 100865 57072118035805 512 =
      (4880240326064966768385543796098, 55663002420492) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 99329 61517131489120 2048 =
      (21074225929701532011014844871813, 55663002420492) :=
  refined_decay_energy_join (i := 99329) (m := 1536) (n := 512)
    (a := 61517131489120) (b := 57072118035805) (c := 55663002420492)
    (x := 16193985603636565242629301075715) (y := 4880240326064966768385543796098)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 101377 55663002420492 512 =
      (4642228196741764674507137263201, 54288677993695) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 99329 61517131489120 2560 =
      (25716454126443296685521982135014, 54288677993695) :=
  refined_decay_energy_join (i := 99329) (m := 2048) (n := 512)
    (a := 61517131489120) (b := 55663002420492) (c := 54288677993695)
    (x := 21074225929701532011014844871813) (y := 4642228196741764674507137263201)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 101889 54288677993695 512 =
      (4415824055943393412648145387689, 52948285757898) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 99329 61517131489120 3072 =
      (30132278182386690098170127522703, 52948285757898) :=
  refined_decay_energy_join (i := 99329) (m := 2560) (n := 512)
    (a := 61517131489120) (b := 54288677993695) (c := 52948285757898)
    (x := 25716454126443296685521982135014) (y := 4415824055943393412648145387689)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 102401 52948285757898 512 =
      (4200461775389102742328624144088, 51640987924327) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 99329 61517131489120 3584 =
      (34332739957775792840498751666791, 51640987924327) :=
  refined_decay_energy_join (i := 99329) (m := 3072) (n := 512)
    (a := 61517131489120) (b := 52948285757898) (c := 51640987924327)
    (x := 30132278182386690098170127522703) (y := 4200461775389102742328624144088)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 102913 51640987924327 512 =
      (3995602837201610573802235518004, 50365967389286) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 99329 61517131489120 4096 =
      (38328342794977403414300987184795, 50365967389286) :=
  refined_decay_energy_join (i := 99329) (m := 3584) (n := 512)
    (a := 61517131489120) (b := 51640987924327) (c := 50365967389286)
    (x := 34332739957775792840498751666791) (y := 3995602837201610573802235518004)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_8 :
    refinedDecayEnergyBlock 99329 61517131489120 4096 =
      (38328342794977403414300987184795, 50365967389286) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
