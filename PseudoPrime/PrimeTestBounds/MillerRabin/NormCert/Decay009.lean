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
    refinedDecayEnergyBlock 103425 50365967389286 512 =
      (3800734987327596611988319846659, 49122427223424) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 103937 49122427223424 512 =
      (3615370954638504052969865196515, 47909590173658) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 103425 50365967389286 1024 =
      (7416105941966100664958185043174, 47909590173658) :=
  refined_decay_energy_join (i := 103425) (m := 512) (n := 512)
    (a := 50365967389286) (b := 49122427223424) (c := 47909590173658)
    (x := 3800734987327596611988319846659) (y := 3615370954638504052969865196515)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 104449 47909590173658 512 =
      (3439047232504354228162188730482, 46726698177362) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 103425 50365967389286 1536 =
      (10855153174470454893120373773656, 46726698177362) :=
  refined_decay_energy_join (i := 103425) (m := 1024) (n := 512)
    (a := 50365967389286) (b := 47909590173658) (c := 46726698177362)
    (x := 7416105941966100664958185043174) (y := 3439047232504354228162188730482)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 104961 46726698177362 512 =
      (3271322919774928671032429989294, 45573011888521) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 103425 50365967389286 2048 =
      (14126476094245383564152803762950, 45573011888521) :=
  refined_decay_energy_join (i := 103425) (m := 1536) (n := 512)
    (a := 50365967389286) (b := 46726698177362) (c := 45573011888521)
    (x := 10855153174470454893120373773656) (y := 3271322919774928671032429989294)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 105473 45573011888521 512 =
      (3111778618303922729613338803855, 44447810215648) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 103425 50365967389286 2560 =
      (17238254712549306293766142566805, 44447810215648) :=
  refined_decay_energy_join (i := 103425) (m := 2048) (n := 512)
    (a := 50365967389286) (b := 45573011888521) (c := 44447810215648)
    (x := 14126476094245383564152803762950) (y := 3111778618303922729613338803855)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 105985 44447810215648 512 =
      (2960015384234614889683116885839, 43350389871063) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 103425 50365967389286 3072 =
      (20198270096783921183449259452644, 43350389871063) :=
  refined_decay_energy_join (i := 103425) (m := 2560) (n := 512)
    (a := 50365967389286) (b := 44447810215648) (c := 43350389871063)
    (x := 17238254712549306293766142566805) (y := 2960015384234614889683116885839)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 106497 43350389871063 512 =
      (2815653730430357156681253696510, 42280064931327) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 103425 50365967389286 3584 =
      (23013923827214278340130513149154, 42280064931327) :=
  refined_decay_energy_join (i := 103425) (m := 3072) (n := 512)
    (a := 50365967389286) (b := 43350389871063) (c := 42280064931327)
    (x := 20198270096783921183449259452644) (y := 2815653730430357156681253696510)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 107009 42280064931327 512 =
      (2678332677563797520203052751244, 41236166408522) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 103425 50365967389286 4096 =
      (25692256504778075860333565900398, 41236166408522) :=
  refined_decay_energy_join (i := 103425) (m := 3584) (n := 512)
    (a := 50365967389286) (b := 42280064931327) (c := 41236166408522)
    (x := 23013923827214278340130513149154) (y := 2678332677563797520203052751244)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_9 :
    refinedDecayEnergyBlock 103425 50365967389286 4096 =
      (25692256504778075860333565900398, 41236166408522) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
