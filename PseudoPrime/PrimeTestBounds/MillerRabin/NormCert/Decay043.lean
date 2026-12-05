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
    refinedDecayEnergyBlock 242689 56096362690 512 =
      (4714793038275765758360441, 54711338565) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 243201 54711338565 512 =
      (4484849867603909322438563, 53360510796) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 242689 56096362690 1024 =
      (9199642905879675080799004, 53360510796) :=
  refined_decay_energy_join (i := 242689) (m := 512) (n := 512)
    (a := 56096362690) (b := 54711338565) (c := 53360510796)
    (x := 4714793038275765758360441) (y := 4484849867603909322438563)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 243713 53360510796 512 =
      (4266121159305226262555872, 52043035095) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 242689 56096362690 1536 =
      (13465764065184901343354876, 52043035095) :=
  refined_decay_energy_join (i := 242689) (m := 1024) (n := 512)
    (a := 56096362690) (b := 53360510796) (c := 52043035095)
    (x := 9199642905879675080799004) (y := 4266121159305226262555872)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 244225 52043035095 512 =
      (4058059975189110081872680, 50758087978) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 242689 56096362690 2048 =
      (17523824040374011425227556, 50758087978) :=
  refined_decay_energy_join (i := 242689) (m := 1536) (n := 512)
    (a := 56096362690) (b := 52043035095) (c := 50758087978)
    (x := 13465764065184901343354876) (y := 4058059975189110081872680)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 244737 50758087978 512 =
      (3860146053613126161620829, 49504866314) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 242689 56096362690 2560 =
      (21383970093987137586848385, 49504866314) :=
  refined_decay_energy_join (i := 242689) (m := 2048) (n := 512)
    (a := 56096362690) (b := 50758087978) (c := 49504866314)
    (x := 17523824040374011425227556) (y := 3860146053613126161620829)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 245249 49504866314 512 =
      (3671884508943422596195979, 48282586812) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 242689 56096362690 3072 =
      (25055854602930560183044364, 48282586812) :=
  refined_decay_energy_join (i := 242689) (m := 2560) (n := 512)
    (a := 56096362690) (b := 49504866314) (c := 48282586812)
    (x := 21383970093987137586848385) (y := 3671884508943422596195979)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 245761 48282586812 512 =
      (3492804588179402765930309, 47090485497) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 242689 56096362690 3584 =
      (28548659191109962948974673, 47090485497) :=
  refined_decay_energy_join (i := 242689) (m := 3072) (n := 512)
    (a := 56096362690) (b := 48282586812) (c := 47090485497)
    (x := 25055854602930560183044364) (y := 3492804588179402765930309)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 246273 47090485497 512 =
      (3322458499533518487899404, 45927817277) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 242689 56096362690 4096 =
      (31871117690643481436874077, 45927817277) :=
  refined_decay_energy_join (i := 242689) (m := 3584) (n := 512)
    (a := 56096362690) (b := 47090485497) (c := 45927817277)
    (x := 28548659191109962948974673) (y := 3322458499533518487899404)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_43 :
    refinedDecayEnergyBlock 242689 56096362690 4096 =
      (31871117690643481436874077, 45927817277) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
