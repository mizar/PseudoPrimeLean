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
    refinedDecayEnergyBlock 78849 167220900699152 512 =
      (41896172161416528101072834282879, 163092201949367) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 79361 163092201949367 512 =
      (39852871733487389135091815818403, 159065441134955) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 78849 167220900699152 1024 =
      (81749043894903917236164650101282, 159065441134955) :=
  refined_decay_energy_join (i := 78849) (m := 512) (n := 512)
    (a := 167220900699152) (b := 163092201949367) (c := 159065441134955)
    (x := 41896172161416528101072834282879) (y := 39852871733487389135091815818403)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 79873 159065441134955 512 =
      (37909224243369668090278126773109, 155138101399306) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 78849 167220900699152 1536 =
      (119658268138273585326442776874391, 155138101399306) :=
  refined_decay_energy_join (i := 78849) (m := 1024) (n := 512)
    (a := 167220900699152) (b := 159065441134955) (c := 155138101399306)
    (x := 81749043894903917236164650101282) (y := 37909224243369668090278126773109)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 80385 155138101399306 512 =
      (36060369559926768176027272156417, 151307728027243) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 78849 167220900699152 2048 =
      (155718637698200353502470049030808, 151307728027243) :=
  refined_decay_energy_join (i := 78849) (m := 1536) (n := 512)
    (a := 167220900699152) (b := 155138101399306) (c := 151307728027243)
    (x := 119658268138273585326442776874391) (y := 36060369559926768176027272156417)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 80897 151307728027243 512 =
      (34301684583431169808473692030432, 147571926910723) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 78849 167220900699152 2560 =
      (190020322281631523310943741061240, 147571926910723) :=
  refined_decay_energy_join (i := 78849) (m := 2048) (n := 512)
    (a := 167220900699152) (b := 151307728027243) (c := 147571926910723)
    (x := 155718637698200353502470049030808) (y := 34301684583431169808473692030432)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 81409 147571926910723 512 =
      (32628771685378155580412825257280, 143928363052436) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 78849 167220900699152 3072 =
      (222649093967009678891356566318520, 143928363052436) :=
  refined_decay_energy_join (i := 78849) (m := 2560) (n := 512)
    (a := 167220900699152) (b := 147571926910723) (c := 143928363052436)
    (x := 190020322281631523310943741061240) (y := 32628771685378155580412825257280)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 81921 143928363052436 512 =
      (31037447712138973122880176651561, 140374759106356) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 78849 167220900699152 3584 =
      (253686541679148652014236742970081, 140374759106356) :=
  refined_decay_energy_join (i := 78849) (m := 3072) (n := 512)
    (a := 167220900699152) (b := 143928363052436) (c := 140374759106356)
    (x := 222649093967009678891356566318520) (y := 31037447712138973122880176651561)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 82433 140374759106356 512 =
      (29523733524898108885706942847052, 136908893954344) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 78849 167220900699152 4096 =
      (283210275204046760899943685817133, 136908893954344) :=
  refined_decay_energy_join (i := 78849) (m := 3584) (n := 512)
    (a := 167220900699152) (b := 140374759106356) (c := 136908893954344)
    (x := 253686541679148652014236742970081) (y := 29523733524898108885706942847052)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_3 :
    refinedDecayEnergyBlock 78849 167220900699152 4096 =
      (283210275204046760899943685817133, 136908893954344) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
