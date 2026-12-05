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
    refinedDecayEnergyBlock 250881 37602516389 512 =
      (2118493067962273050750187, 36674106952) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 251393 36674106952 512 =
      (2015172942263598252478360, 35768620027) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 250881 37602516389 1024 =
      (4133666010225871303228547, 35768620027) :=
  refined_decay_energy_join (i := 250881) (m := 512) (n := 512)
    (a := 37602516389) (b := 36674106952) (c := 35768620027)
    (x := 2118493067962273050750187) (y := 2015172942263598252478360)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 251905 35768620027 512 =
      (1916891798214881964274660, 34885489656) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 250881 37602516389 1536 =
      (6050557808440753267503207, 34885489656) :=
  refined_decay_energy_join (i := 250881) (m := 1024) (n := 512)
    (a := 37602516389) (b := 35768620027) (c := 34885489656)
    (x := 4133666010225871303228547) (y := 1916891798214881964274660)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 252417 34885489656 512 =
      (1823403882370171532733485, 34024163847) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 250881 37602516389 2048 =
      (7873961690810924800236692, 34024163847) :=
  refined_decay_energy_join (i := 250881) (m := 1536) (n := 512)
    (a := 37602516389) (b := 34885489656) (c := 34024163847)
    (x := 6050557808440753267503207) (y := 1823403882370171532733485)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 252929 34024163847 512 =
      (1734475425856584437561917, 33184104253) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 250881 37602516389 2560 =
      (9608437116667509237798609, 33184104253) :=
  refined_decay_energy_join (i := 250881) (m := 2048) (n := 512)
    (a := 37602516389) (b := 34024163847) (c := 33184104253)
    (x := 7873961690810924800236692) (y := 1734475425856584437561917)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 253441 33184104253 512 =
      (1649884061853468767617785, 32364785806) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 250881 37602516389 3072 =
      (11258321178520978005416394, 32364785806) :=
  refined_decay_energy_join (i := 250881) (m := 2560) (n := 512)
    (a := 37602516389) (b := 33184104253) (c := 32364785806)
    (x := 9608437116667509237798609) (y := 1649884061853468767617785)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 253953 32364785806 512 =
      (1569418266813270164743950, 31565696400) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 250881 37602516389 3584 =
      (12827739445334248170160344, 31565696400) :=
  refined_decay_energy_join (i := 250881) (m := 3072) (n := 512)
    (a := 37602516389) (b := 32364785806) (c := 31565696400)
    (x := 11258321178520978005416394) (y := 1569418266813270164743950)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 254465 31565696400 512 =
      (1492876835113927965100863, 30786336582) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 250881 37602516389 4096 =
      (14320616280448176135261207, 30786336582) :=
  refined_decay_energy_join (i := 250881) (m := 3584) (n := 512)
    (a := 37602516389) (b := 31565696400) (c := 30786336582)
    (x := 12827739445334248170160344) (y := 1492876835113927965100863)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_45 :
    refinedDecayEnergyBlock 250881 37602516389 4096 =
      (14320616280448176135261207, 30786336582) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
