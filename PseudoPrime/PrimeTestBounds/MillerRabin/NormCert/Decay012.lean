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
    refinedDecayEnergyBlock 115713 27641428963045 512 =
      (1144759378919505200348095669356, 26958959650152) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 116225 26958959650152 512 =
      (1088928805190351696310104079349, 26293340564631) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 115713 27641428963045 1024 =
      (2233688184109856896658199748705, 26293340564631) :=
  refined_decay_energy_join (i := 115713) (m := 512) (n := 512)
    (a := 27641428963045) (b := 26958959650152) (c := 26293340564631)
    (x := 1144759378919505200348095669356) (y := 1088928805190351696310104079349)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 116737 26293340564631 512 =
      (1035821120672990382314547976716, 25644155672888) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 115713 27641428963045 1536 =
      (3269509304782847278972747725421, 25644155672888) :=
  refined_decay_energy_join (i := 115713) (m := 1024) (n := 512)
    (a := 27641428963045) (b := 26293340564631) (c := 25644155672888)
    (x := 2233688184109856896658199748705) (y := 1035821120672990382314547976716)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 117249 25644155672888 512 =
      (985303528492803020082410560559, 25010999213225) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 115713 27641428963045 2048 =
      (4254812833275650299055158285980, 25010999213225) :=
  refined_decay_energy_join (i := 115713) (m := 1536) (n := 512)
    (a := 27641428963045) (b := 25644155672888) (c := 25010999213225)
    (x := 3269509304782847278972747725421) (y := 985303528492803020082410560559)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 117761 25010999213225 512 =
      (937249708356689733207947562214, 24393475442268) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 115713 27641428963045 2560 =
      (5192062541632340032263105848194, 24393475442268) :=
  refined_decay_energy_join (i := 115713) (m := 2048) (n := 512)
    (a := 27641428963045) (b := 25010999213225) (c := 24393475442268)
    (x := 4254812833275650299055158285980) (y := 937249708356689733207947562214)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 118273 24393475442268 512 =
      (891539500684549441326539652677, 23791198387546) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 115713 27641428963045 3072 =
      (6083602042316889473589645500871, 23791198387546) :=
  refined_decay_energy_join (i := 115713) (m := 2560) (n := 512)
    (a := 27641428963045) (b := 24393475442268) (c := 23791198387546)
    (x := 5192062541632340032263105848194) (y := 891539500684549441326539652677)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 118785 23791198387546 512 =
      (848058606147658032241627581713, 23203791606292) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 115713 27641428963045 3584 =
      (6931660648464547505831273082584, 23203791606292) :=
  refined_decay_energy_join (i := 115713) (m := 3072) (n := 512)
    (a := 27641428963045) (b := 23791198387546) (c := 23203791606292)
    (x := 6083602042316889473589645500871) (y := 848058606147658032241627581713)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 119297 23203791606292 512 =
      (806698299861325165014413755590, 22630887950154) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 115713 27641428963045 4096 =
      (7738358948325872670845686838174, 22630887950154) :=
  refined_decay_energy_join (i := 115713) (m := 3584) (n := 512)
    (a := 27641428963045) (b := 23203791606292) (c := 22630887950154)
    (x := 6931660648464547505831273082584) (y := 806698299861325165014413755590)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_12 :
    refinedDecayEnergyBlock 115713 27641428963045 4096 =
      (7738358948325872670845686838174, 22630887950154) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
