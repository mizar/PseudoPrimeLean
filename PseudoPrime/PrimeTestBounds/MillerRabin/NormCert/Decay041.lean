/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineDecayEnergy
import all PseudoPrime.PrimeTestBounds.MillerRabin.DecayEnergyCheck

/-! # Kernel certificates for consecutive blocks of the rounded decay recurrence. -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.NormCert

private theorem block0 :
    refinedDecayEnergyBlock 234497 83685939297 512 = (10492964872222808737763038, 81619726097) :=
  decayEnergy% 234497 83685939297 512

private theorem block1 :
    refinedDecayEnergyBlock 235009 81619726097 512 = (9981216937360465058033348, 79604527872) :=
  decayEnergy% 235009 81619726097 512

private theorem through1 :
    refinedDecayEnergyBlock 234497 83685939297 1024 = (20474181809583273795796386, 79604527872) :=
  refined_decay_energy_join (i := 234497) (m := 512) (n := 512) (a := 83685939297) (b :=
    81619726097) (c := 79604527872) (x := 10492964872222808737763038) (y :=
    9981216937360465058033348) block0 block1

private theorem block2 :
    refinedDecayEnergyBlock 235521 79604527872 512 = (9494427240305682745733545, 77639085068) :=
  decayEnergy% 235521 79604527872 512

private theorem through2 :
    refinedDecayEnergyBlock 234497 83685939297 1536 = (29968609049888956541529931, 77639085068) :=
  refined_decay_energy_join (i := 234497) (m := 1024) (n := 512) (a := 83685939297) (b :=
    79604527872) (c := 77639085068) (x := 20474181809583273795796386) (y :=
    9494427240305682745733545) through1 block2

private theorem block3 :
    refinedDecayEnergyBlock 236033 77639085068 512 = (9031378559894036888791319, 75722169235) :=
  decayEnergy% 236033 77639085068 512

private theorem through3 :
    refinedDecayEnergyBlock 234497 83685939297 2048 = (38999987609782993430321250, 75722169235) :=
  refined_decay_energy_join (i := 234497) (m := 1536) (n := 512) (a := 83685939297) (b :=
    77639085068) (c := 75722169235) (x := 29968609049888956541529931) (y :=
    9031378559894036888791319) through2 block3

private theorem block4 :
    refinedDecayEnergyBlock 236545 75722169235 512 = (8590913031499768864321041, 73852582222) :=
  decayEnergy% 236545 75722169235 512

private theorem through4 :
    refinedDecayEnergyBlock 234497 83685939297 2560 = (47590900641282762294642291, 73852582222) :=
  refined_decay_energy_join (i := 234497) (m := 2048) (n := 512) (a := 83685939297) (b :=
    75722169235) (c := 73852582222) (x := 38999987609782993430321250) (y :=
    8590913031499768864321041) through3 block4

private theorem block5 :
    refinedDecayEnergyBlock 237057 73852582222 512 = (8171929259368602019821044, 72029155475) :=
  decayEnergy% 237057 73852582222 512

private theorem through5 :
    refinedDecayEnergyBlock 234497 83685939297 3072 = (55762829900651364314463335, 72029155475) :=
  refined_decay_energy_join (i := 234497) (m := 2560) (n := 512) (a := 83685939297) (b :=
    73852582222) (c := 72029155475) (x := 47590900641282762294642291) (y :=
    8171929259368602019821044) through4 block5

private theorem block6 :
    refinedDecayEnergyBlock 237569 72029155475 512 = (7773379568098358555610046, 70250749290) :=
  decayEnergy% 237569 72029155475 512

private theorem through6 :
    refinedDecayEnergyBlock 234497 83685939297 3584 = (63536209468749722870073381, 70250749290) :=
  refined_decay_energy_join (i := 234497) (m := 3072) (n := 512) (a := 83685939297) (b :=
    72029155475) (c := 70250749290) (x := 55762829900651364314463335) (y :=
    7773379568098358555610046) through5 block6

private theorem block7 :
    refinedDecayEnergyBlock 238081 70250749290 512 = (7394267373119928582808710, 68516252112) :=
  decayEnergy% 238081 70250749290 512

private theorem through7 :
    refinedDecayEnergyBlock 234497 83685939297 4096 = (70930476841869651452882091, 68516252112) :=
  refined_decay_energy_join (i := 234497) (m := 3584) (n := 512) (a := 83685939297) (b :=
    70250749290) (c := 68516252112) (x := 63536209468749722870073381) (y :=
    7394267373119928582808710) through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_41 :
    refinedDecayEnergyBlock 234497 83685939297 4096 = (70930476841869651452882091, 68516252112) :=
  through7

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
