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
    refinedDecayEnergyBlock 189441 755266732449 512 =
      (854661104989565914596446022, 736619130388) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 189953 736619130388 512 =
      (812978791051129475787989400, 718431939257) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 189441 755266732449 1024 =
      (1667639896040695390384435422, 718431939257) :=
  refined_decay_energy_join (i := 189441) (m := 512) (n := 512)
    (a := 755266732449) (b := 736619130388) (c := 718431939257)
    (x := 854661104989565914596446022) (y := 812978791051129475787989400)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 190465 718431939257 512 =
      (773329347550100242631663272, 700693791474) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 189441 755266732449 1536 =
      (2440969243590795633016098694, 700693791474) :=
  refined_decay_energy_join (i := 189441) (m := 1024) (n := 512)
    (a := 755266732449) (b := 718431939257) (c := 700693791474)
    (x := 1667639896040695390384435422) (y := 773329347550100242631663272)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 190977 700693791474 512 =
      (735613630209262299129035898, 683393600117) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 189441 755266732449 2048 =
      (3176582873800057932145134592, 683393600117) :=
  refined_decay_energy_join (i := 189441) (m := 1536) (n := 512)
    (a := 755266732449) (b := 700693791474) (c := 683393600117)
    (x := 2440969243590795633016098694) (y := 735613630209262299129035898)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 191489 683393600117 512 =
      (699737330127880045295465650, 666520552021) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 189441 755266732449 2560 =
      (3876320203927937977440600242, 666520552021) :=
  refined_decay_energy_join (i := 189441) (m := 2048) (n := 512)
    (a := 755266732449) (b := 683393600117) (c := 666520552021)
    (x := 3176582873800057932145134592) (y := 699737330127880045295465650)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 192001 666520552021 512 =
      (665610737834914733933100985, 650064100947) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 189441 755266732449 3072 =
      (4541930941762852711373701227, 650064100947) :=
  refined_decay_energy_join (i := 189441) (m := 2560) (n := 512)
    (a := 755266732449) (b := 666520552021) (c := 650064100947)
    (x := 3876320203927937977440600242) (y := 665610737834914733933100985)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 192513 650064100947 512 =
      (633148519075907517377427150, 634013961100) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 189441 755266732449 3584 =
      (5175079460838760228751128377, 634013961100) :=
  refined_decay_energy_join (i := 189441) (m := 3072) (n := 512)
    (a := 755266732449) (b := 650064100947) (c := 634013961100)
    (x := 4541930941762852711373701227) (y := 633148519075907517377427150)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 193025 634013961100 512 =
      (602269501412651227815687902, 618360100619) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 189441 755266732449 4096 =
      (5777348962251411456566816279, 618360100619) :=
  refined_decay_energy_join (i := 189441) (m := 3584) (n := 512)
    (a := 755266732449) (b := 634013961100) (c := 618360100619)
    (x := 5175079460838760228751128377) (y := 602269501412651227815687902)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_30 :
    refinedDecayEnergyBlock 189441 755266732449 4096 =
      (5777348962251411456566816279, 618360100619) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
