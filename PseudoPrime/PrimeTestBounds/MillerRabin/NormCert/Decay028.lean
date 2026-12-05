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
    refinedDecayEnergyBlock 181249 1126725564904 512 =
      (1902083269576706831273261252, 1098906611574) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 181761 1098906611574 512 =
      (1809317573840983001487747610, 1071774510652) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 181249 1126725564904 1024 =
      (3711400843417689832761008862, 1071774510652) :=
  refined_decay_energy_join (i := 181249) (m := 512) (n := 512)
    (a := 1126725564904) (b := 1098906611574) (c := 1071774510652)
    (x := 1902083269576706831273261252) (y := 1809317573840983001487747610)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 182273 1071774510652 512 =
      (1721076114480497664469096401, 1045312303700) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 181249 1126725564904 1536 =
      (5432476957898187497230105263, 1045312303700) :=
  refined_decay_energy_join (i := 181249) (m := 1024) (n := 512)
    (a := 1126725564904) (b := 1071774510652) (c := 1045312303700)
    (x := 3711400843417689832761008862) (y := 1721076114480497664469096401)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 182785 1045312303700 512 =
      (1637138241887801163322256029, 1019503450958) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 181249 1126725564904 2048 =
      (7069615199785988660552361292, 1019503450958) :=
  refined_decay_energy_join (i := 181249) (m := 1536) (n := 512)
    (a := 1126725564904) (b := 1045312303700) (c := 1019503450958)
    (x := 5432476957898187497230105263) (y := 1637138241887801163322256029)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 183297 1019503450958 512 =
      (1557294067641701722222326616, 994331821060) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 181249 1126725564904 2560 =
      (8626909267427690382774687908, 994331821060) :=
  refined_decay_energy_join (i := 181249) (m := 2048) (n := 512)
    (a := 1126725564904) (b := 1019503450958) (c := 994331821060)
    (x := 7069615199785988660552361292) (y := 1557294067641701722222326616)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 183809 994331821060 512 =
      (1481343939714246508471218845, 969781680924) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 181249 1126725564904 3072 =
      (10108253207141936891245906753, 969781680924) :=
  refined_decay_energy_join (i := 181249) (m := 2560) (n := 512)
    (a := 1126725564904) (b := 994331821060) (c := 969781680924)
    (x := 8626909267427690382774687908) (y := 1481343939714246508471218845)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 184321 969781680924 512 =
      (1409097943270598972945409778, 945837685904) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 181249 1126725564904 3584 =
      (11517351150412535864191316531, 945837685904) :=
  refined_decay_energy_join (i := 181249) (m := 3072) (n := 512)
    (a := 1126725564904) (b := 969781680924) (c := 945837685904)
    (x := 10108253207141936891245906753) (y := 1409097943270598972945409778)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 184833 945837685904 512 =
      (1340375425620037036162946979, 922484870228) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 181249 1126725564904 4096 =
      (12857726576032572900354263510, 922484870228) :=
  refined_decay_energy_join (i := 181249) (m := 3584) (n := 512)
    (a := 1126725564904) (b := 945837685904) (c := 922484870228)
    (x := 11517351150412535864191316531) (y := 1340375425620037036162946979)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_28 :
    refinedDecayEnergyBlock 181249 1126725564904 4096 =
      (12857726576032572900354263510, 922484870228) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
