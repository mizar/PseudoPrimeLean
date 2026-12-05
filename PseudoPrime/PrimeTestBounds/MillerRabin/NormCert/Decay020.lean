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
    refinedDecayEnergyBlock 148481 5580708258247 512 =
      (46662915279768432219983606045, 5442920080381) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 148993 5442920080381 512 =
      (44387138046676906140949217933, 5308533904746) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 148481 5580708258247 1024 =
      (91050053326445338360932823978, 5308533904746) :=
  refined_decay_energy_join (i := 148481) (m := 512) (n := 512)
    (a := 5580708258247) (b := 5442920080381) (c := 5308533904746)
    (x := 46662915279768432219983606045) (y := 44387138046676906140949217933)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 149505 5308533904746 512 =
      (42222351778875271789630280165, 5177465735602) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 148481 5580708258247 1536 =
      (133272405105320610150563104143, 5177465735602) :=
  refined_decay_energy_join (i := 148481) (m := 1024) (n := 512)
    (a := 5580708258247) (b := 5308533904746) (c := 5177465735602)
    (x := 91050053326445338360932823978) (y := 42222351778875271789630280165)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 150017 5177465735602 512 =
      (40163143383106569529266172943, 5049633651085) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 148481 5580708258247 2048 =
      (173435548488427179679829277086, 5049633651085) :=
  refined_decay_energy_join (i := 148481) (m := 1536) (n := 512)
    (a := 5580708258247) (b := 5177465735602) (c := 5049633651085)
    (x := 133272405105320610150563104143) (y := 40163143383106569529266172943)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 150529 5049633651085 512 =
      (38204363765997320978971404235, 4924957751990) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 148481 5580708258247 2560 =
      (211639912254424500658800681321, 4924957751990) :=
  refined_decay_energy_join (i := 148481) (m := 2048) (n := 512)
    (a := 5580708258247) (b := 5049633651085) (c := 4924957751990)
    (x := 173435548488427179679829277086) (y := 38204363765997320978971404235)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 151041 4924957751990 512 =
      (36341114958175805926214938883, 4803360111809) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 148481 5580708258247 3072 =
      (247981027212600306585015620204, 4803360111809) :=
  refined_decay_energy_join (i := 148481) (m := 2560) (n := 512)
    (a := 5580708258247) (b := 4924957751990) (c := 4803360111809)
    (x := 211639912254424500658800681321) (y := 36341114958175805926214938883)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 151553 4803360111809 512 =
      (34568737866983992596658481538, 4684764728066) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 148481 5580708258247 3584 =
      (282549765079584299181674101742, 4684764728066) :=
  refined_decay_energy_join (i := 148481) (m := 3072) (n := 512)
    (a := 5580708258247) (b := 4803360111809) (c := 4684764728066)
    (x := 247981027212600306585015620204) (y := 34568737866983992596658481538)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 152065 4684764728066 512 =
      (32882800626609854087010996193, 4569097474785) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 148481 5580708258247 4096 =
      (315432565706194153268685097935, 4569097474785) :=
  refined_decay_energy_join (i := 148481) (m := 3584) (n := 512)
    (a := 5580708258247) (b := 4684764728066) (c := 4569097474785)
    (x := 282549765079584299181674101742) (y := 32882800626609854087010996193)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_20 :
    refinedDecayEnergyBlock 148481 5580708258247 4096 =
      (315432565706194153268685097935, 4569097474785) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
