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
    refinedDecayEnergyBlock 287745 6215654177 512 =
      (57885117016970357008749, 6062189123) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 288257 6062189123 512 =
      (55062026385509885998669, 5912513135) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 287745 6215654177 1024 =
      (112947143402480243007418, 5912513135) :=
  refined_decay_energy_join (i := 287745) (m := 512) (n := 512)
    (a := 6215654177) (b := 6062189123) (c := 5912513135)
    (x := 57885117016970357008749) (y := 55062026385509885998669)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 288769 5912513135 511 =
      (52243595156791333512702, 0) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 287745 6215654177 1535 =
      (165190738559271576520120, 0) :=
  refined_decay_energy_join (i := 287745) (m := 1024) (n := 511)
    (a := 6215654177) (b := 5912513135) (c := 0)
    (x := 112947143402480243007418) (y := 52243595156791333512702)
    through1 block2

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_54 :
    refinedDecayEnergyBlock 287745 6215654177 1535 =
      (165190738559271576520120, 0) :=
  through2

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
