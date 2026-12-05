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
    refinedDecayEnergyBlock 218113 186246483132 512 =
      (51971995279275714538806196, 181648041061) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 218625 181648041061 512 =
      (49437291152939179417653556, 177163134939) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 218113 186246483132 1024 =
      (101409286432214893956459752, 177163134939) :=
  refined_decay_energy_join (i := 218113) (m := 512) (n := 512)
    (a := 186246483132) (b := 181648041061) (c := 177163134939)
    (x := 51971995279275714538806196) (y := 49437291152939179417653556)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 219137 177163134939 512 =
      (47026206012009586578769711, 172788961548) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 218113 186246483132 1536 =
      (148435492444224480535229463, 172788961548) :=
  refined_decay_energy_join (i := 218113) (m := 1024) (n := 512)
    (a := 186246483132) (b := 177163134939) (c := 172788961548)
    (x := 101409286432214893956459752) (y := 47026206012009586578769711)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 219649 172788961548 512 =
      (44732710878068638460145502, 168522786883) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 218113 186246483132 2048 =
      (193168203322293118995374965, 168522786883) :=
  refined_decay_energy_join (i := 218113) (m := 1536) (n := 512)
    (a := 186246483132) (b := 172788961548) (c := 168522786883)
    (x := 148435492444224480535229463) (y := 44732710878068638460145502)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 220161 168522786883 512 =
      (42551070823797251025545920, 164361944454) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 218113 186246483132 2560 =
      (235719274146090370020920885, 164361944454) :=
  refined_decay_energy_join (i := 218113) (m := 2048) (n := 512)
    (a := 186246483132) (b := 168522786883) (c := 164361944454)
    (x := 193168203322293118995374965) (y := 42551070823797251025545920)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 220673 164361944454 512 =
      (40475830615774016277184364, 160303833589) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 218113 186246483132 3072 =
      (276195104761864386298105249, 160303833589) :=
  refined_decay_energy_join (i := 218113) (m := 2560) (n := 512)
    (a := 186246483132) (b := 164361944454) (c := 160303833589)
    (x := 235719274146090370020920885) (y := 40475830615774016277184364)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 221185 160303833589 512 =
      (38501801060741957132976186, 156345917830) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 218113 186246483132 3584 =
      (314696905822606343431081435, 156345917830) :=
  refined_decay_energy_join (i := 218113) (m := 3072) (n := 512)
    (a := 186246483132) (b := 160303833589) (c := 156345917830)
    (x := 276195104761864386298105249) (y := 38501801060741957132976186)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 221697 156345917830 512 =
      (36624046061962033837955279, 152485723357) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 218113 186246483132 4096 =
      (351320951884568377269036714, 152485723357) :=
  refined_decay_energy_join (i := 218113) (m := 3584) (n := 512)
    (a := 186246483132) (b := 156345917830) (c := 152485723357)
    (x := 314696905822606343431081435) (y := 36624046061962033837955279)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_37 :
    refinedDecayEnergyBlock 218113 186246483132 4096 =
      (351320951884568377269036714, 152485723357) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
