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
    refinedDecayEnergyBlock 168961 2053027834976 512 =
      (6315138853504252568178399270, 2002338397115) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 169473 2002338397115 512 =
      (6007145897209187057662851821, 1952900485930) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 168961 2053027834976 1024 =
      (12322284750713439625841251091, 1952900485930) :=
  refined_decay_energy_join (i := 168961) (m := 512) (n := 512)
    (a := 2053027834976) (b := 2002338397115) (c := 1952900485930)
    (x := 6315138853504252568178399270) (y := 6007145897209187057662851821)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 169985 1952900485930 512 =
      (5714173934659248054664898533, 1904683201130) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 168961 2053027834976 1536 =
      (18036458685372687680506149624, 1904683201130) :=
  refined_decay_energy_join (i := 168961) (m := 1024) (n := 512)
    (a := 2053027834976) (b := 1952900485930) (c := 1904683201130)
    (x := 12322284750713439625841251091) (y := 5714173934659248054664898533)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 170497 1904683201130 512 =
      (5435490383320287762582137727, 1857656405320) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 168961 2053027834976 2048 =
      (23471949068692975443088287351, 1857656405320) :=
  refined_decay_energy_join (i := 168961) (m := 1536) (n := 512)
    (a := 2053027834976) (b := 1904683201130) (c := 1857656405320)
    (x := 18036458685372687680506149624) (y := 5435490383320287762582137727)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 171009 1857656405320 512 =
      (5170398389100929979849799973, 1811790705233) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 168961 2053027834976 2560 =
      (28642347457793905422938087324, 1811790705233) :=
  refined_decay_energy_join (i := 168961) (m := 2048) (n := 512)
    (a := 2053027834976) (b := 1857656405320) (c := 1811790705233)
    (x := 23471949068692975443088287351) (y := 5170398389100929979849799973)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 171521 1811790705233 512 =
      (4918235084011397866507577142, 1767057433322) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 168961 2053027834976 3072 =
      (33560582541805303289445664466, 1767057433322) :=
  refined_decay_energy_join (i := 168961) (m := 2560) (n := 512)
    (a := 2053027834976) (b := 1811790705233) (c := 1767057433322)
    (x := 28642347457793905422938087324) (y := 4918235084011397866507577142)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 172033 1767057433322 512 =
      (4678369928480421892596508116, 1723428629833) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 168961 2053027834976 3584 =
      (38238952470285725182042172582, 1723428629833) :=
  refined_decay_energy_join (i := 168961) (m := 3072) (n := 512)
    (a := 2053027834976) (b := 1767057433322) (c := 1723428629833)
    (x := 33560582541805303289445664466) (y := 4678369928480421892596508116)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 172545 1723428629833 512 =
      (4450203134635191058297718128, 1680877025348) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 168961 2053027834976 4096 =
      (42689155604920916240339890710, 1680877025348) :=
  refined_decay_energy_join (i := 168961) (m := 3584) (n := 512)
    (a := 2053027834976) (b := 1723428629833) (c := 1680877025348)
    (x := 38238952470285725182042172582) (y := 4450203134635191058297718128)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_25 :
    refinedDecayEnergyBlock 168961 2053027834976 4096 =
      (42689155604920916240339890710, 1680877025348) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
