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
    refinedDecayEnergyBlock 209921 277847103404 512 =
      (115665802659284917094663204, 270987033975) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 210433 270987033975 512 =
      (110024714896255080909707309, 264296340271) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 209921 277847103404 1024 =
      (225690517555539998004370513, 264296340271) :=
  refined_decay_energy_join (i := 209921) (m := 512) (n := 512)
    (a := 277847103404) (b := 270987033975) (c := 264296340271)
    (x := 115665802659284917094663204) (y := 110024714896255080909707309)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 210945 264296340271 512 =
      (104658746229123373702102511, 257770840368) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 209921 277847103404 1536 =
      (330349263784663371706473024, 257770840368) :=
  refined_decay_energy_join (i := 209921) (m := 1024) (n := 512)
    (a := 277847103404) (b := 264296340271) (c := 257770840368)
    (x := 225690517555539998004370513) (y := 104658746229123373702102511)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 211457 257770840368 512 =
      (99554478946308339518335630, 251406455648) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 209921 277847103404 2048 =
      (429903742730971711224808654, 251406455648) :=
  refined_decay_energy_join (i := 209921) (m := 1536) (n := 512)
    (a := 277847103404) (b := 257770840368) (c := 251406455648)
    (x := 330349263784663371706473024) (y := 99554478946308339518335630)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 211969 251406455648 512 =
      (94699149716740469061909608, 245199208144) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 209921 277847103404 2560 =
      (524602892447712180286718262, 245199208144) :=
  refined_decay_energy_join (i := 209921) (m := 2048) (n := 512)
    (a := 277847103404) (b := 251406455648) (c := 245199208144)
    (x := 429903742730971711224808654) (y := 94699149716740469061909608)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 212481 245199208144 512 =
      (90080617683852134810850847, 239145218118) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 209921 277847103404 3072 =
      (614683510131564315097569109, 239145218118) :=
  refined_decay_energy_join (i := 209921) (m := 2560) (n := 512)
    (a := 277847103404) (b := 245199208144) (c := 239145218118)
    (x := 524602892447712180286718262) (y := 90080617683852134810850847)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 212993 239145218118 512 =
      (85687334117943509551225175, 233240701653) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 209921 277847103404 3584 =
      (700370844249507824648794284, 233240701653) :=
  refined_decay_energy_join (i := 209921) (m := 3072) (n := 512)
    (a := 277847103404) (b := 239145218118) (c := 233240701653)
    (x := 614683510131564315097569109) (y := 85687334117943509551225175)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 213505 233240701653 512 =
      (81508313523229496408702130, 227481968218) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 209921 277847103404 4096 =
      (781879157772737321057496414, 227481968218) :=
  refined_decay_energy_join (i := 209921) (m := 3584) (n := 512)
    (a := 277847103404) (b := 233240701653) (c := 227481968218)
    (x := 700370844249507824648794284) (y := 81508313523229496408702130)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_35 :
    refinedDecayEnergyBlock 209921 277847103404 4096 =
      (781879157772737321057496414, 227481968218) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
