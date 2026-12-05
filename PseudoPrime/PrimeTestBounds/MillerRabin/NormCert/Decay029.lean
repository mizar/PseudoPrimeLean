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
    refinedDecayEnergyBlock 185345 922484870228 512 =
      (1275004544717026452387477320, 899708637616) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 185857 899708637616 512 =
      (1212821839283933115266122306, 877494752206) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 185345 922484870228 1024 =
      (2487826384000959567653599626, 877494752206) :=
  refined_decay_energy_join (i := 185345) (m := 512) (n := 512)
    (a := 922484870228) (b := 899708637616) (c := 877494752206)
    (x := 1275004544717026452387477320) (y := 1212821839283933115266122306)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 186369 877494752206 512 =
      (1153671820196988294646559981, 855829329575) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 185345 922484870228 1536 =
      (3641498204197947862300159607, 855829329575) :=
  refined_decay_energy_join (i := 185345) (m := 1024) (n := 512)
    (a := 922484870228) (b := 877494752206) (c := 855829329575)
    (x := 2487826384000959567653599626) (y := 1153671820196988294646559981)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 186881 855829329575 512 =
      (1097406581578003181432961031, 834698828130) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 185345 922484870228 2048 =
      (4738904785775951043733120638, 834698828130) :=
  refined_decay_energy_join (i := 185345) (m := 1536) (n := 512)
    (a := 922484870228) (b := 855829329575) (c := 834698828130)
    (x := 3641498204197947862300159607) (y := 1097406581578003181432961031)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 187393 834698828130 512 =
      (1043885430997227277236248153, 814090040621) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 185345 922484870228 2560 =
      (5782790216773178320969368791, 814090040621) :=
  refined_decay_energy_join (i := 185345) (m := 2048) (n := 512)
    (a := 922484870228) (b := 834698828130) (c := 814090040621)
    (x := 4738904785775951043733120638) (y := 1043885430997227277236248153)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 187905 814090040621 512 =
      (992974537744426186337559315, 793990085894) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 185345 922484870228 3072 =
      (6775764754517604507306928106, 793990085894) :=
  refined_decay_energy_join (i := 185345) (m := 2560) (n := 512)
    (a := 922484870228) (b := 814090040621) (c := 793990085894)
    (x := 5782790216773178320969368791) (y := 992974537744426186337559315)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 188417 793990085894 512 =
      (944546598064279581422655680, 774386400808) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 185345 922484870228 3584 =
      (7720311352581884088729583786, 774386400808) :=
  refined_decay_energy_join (i := 185345) (m := 3072) (n := 512)
    (a := 922484870228) (b := 793990085894) (c := 774386400808)
    (x := 6775764754517604507306928106) (y := 944546598064279581422655680)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 188929 774386400808 512 =
      (898480516875154692832899202, 755266732449) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 185345 922484870228 4096 =
      (8618791869457038781562482988, 755266732449) :=
  refined_decay_energy_join (i := 185345) (m := 3584) (n := 512)
    (a := 922484870228) (b := 774386400808) (c := 755266732449)
    (x := 7720311352581884088729583786) (y := 898480516875154692832899202)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_29 :
    refinedDecayEnergyBlock 185345 922484870228 4096 =
      (8618791869457038781562482988, 755266732449) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
