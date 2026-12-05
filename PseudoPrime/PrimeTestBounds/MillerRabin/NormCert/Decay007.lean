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
    refinedDecayEnergyBlock 95233 75137194077927 512 =
      (8458691273999322262046284077791, 73282050145833) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 95745 73282050145833 512 =
      (8046156032514168084725142455522, 71472709880622) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 95233 75137194077927 1024 =
      (16504847306513490346771426533313, 71472709880622) :=
  refined_decay_energy_join (i := 95233) (m := 512) (n := 512)
    (a := 75137194077927) (b := 73282050145833) (c := 71472709880622)
    (x := 8458691273999322262046284077791) (y := 8046156032514168084725142455522)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 96257 71472709880622 512 =
      (7653740372173397467345656708386, 69708042385750) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 95233 75137194077927 1536 =
      (24158587678686887814117083241699, 69708042385750) :=
  refined_decay_energy_join (i := 95233) (m := 1024) (n := 512)
    (a := 75137194077927) (b := 71472709880622) (c := 69708042385750)
    (x := 16504847306513490346771426533313) (y := 7653740372173397467345656708386)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 96769 69708042385750 512 =
      (7280463049427631852611634973281, 67986944686566) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 95233 75137194077927 2048 =
      (31439050728114519666728718214980, 67986944686566) :=
  refined_decay_energy_join (i := 95233) (m := 1536) (n := 512)
    (a := 75137194077927) (b := 69708042385750) (c := 67986944686566)
    (x := 24158587678686887814117083241699) (y := 7280463049427631852611634973281)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 97281 67986944686566 512 =
      (6925390676536098345902116679478, 66308341041003) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 95233 75137194077927 2560 =
      (38364441404650618012630834894458, 66308341041003) :=
  refined_decay_energy_join (i := 95233) (m := 2048) (n := 512)
    (a := 75137194077927) (b := 67986944686566) (c := 66308341041003)
    (x := 31439050728114519666728718214980) (y := 6925390676536098345902116679478)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 97793 66308341041003 512 =
      (6587635387618738613776069000035, 64671182267121) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 95233 75137194077927 3072 =
      (44952076792269356626406903894493, 64671182267121) :=
  refined_decay_energy_join (i := 95233) (m := 2560) (n := 512)
    (a := 75137194077927) (b := 66308341041003) (c := 64671182267121)
    (x := 38364441404650618012630834894458) (y := 6587635387618738613776069000035)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 98305 64671182267121 512 =
      (6266352618523532175908949141273, 63074445087405) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 95233 75137194077927 3584 =
      (51218429410792888802315853035766, 63074445087405) :=
  refined_decay_energy_join (i := 95233) (m := 3072) (n := 512)
    (a := 75137194077927) (b := 64671182267121) (c := 63074445087405)
    (x := 44952076792269356626406903894493) (y := 6266352618523532175908949141273)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 98817 63074445087405 512 =
      (5960738994977256572958088132413, 61517131489120) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 95233 75137194077927 4096 =
      (57179168405770145375273941168179, 61517131489120) :=
  refined_decay_energy_join (i := 95233) (m := 3584) (n := 512)
    (a := 75137194077927) (b := 63074445087405) (c := 61517131489120)
    (x := 51218429410792888802315853035766) (y := 5960738994977256572958088132413)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_7 :
    refinedDecayEnergyBlock 95233 75137194077927 4096 =
      (57179168405770145375273941168179, 61517131489120) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
