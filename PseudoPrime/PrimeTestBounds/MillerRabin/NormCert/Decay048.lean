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
    refinedDecayEnergyBlock 263169 20636698568 512 =
      (638077851921712607091384, 20127176670) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 263681 20127176670 512 =
      (606958428076387648343894, 19630234901) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 263169 20636698568 1024 =
      (1245036279998100255435278, 19630234901) :=
  refined_decay_energy_join (i := 263169) (m := 512) (n := 512)
    (a := 20636698568) (b := 20127176670) (c := 19630234901)
    (x := 638077851921712607091384) (y := 606958428076387648343894)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 264193 19630234901 512 =
      (577356715772704762245687, 19145562676) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 263169 20636698568 1536 =
      (1822392995770805017680965, 19145562676) :=
  refined_decay_energy_join (i := 263169) (m := 1024) (n := 512)
    (a := 20636698568) (b := 19630234901) (c := 19145562676)
    (x := 1245036279998100255435278) (y := 577356715772704762245687)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 264705 19145562676 512 =
      (549198696897588817995378, 18672857059) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 263169 20636698568 2048 =
      (2371591692668393835676343, 18672857059) :=
  refined_decay_energy_join (i := 263169) (m := 1536) (n := 512)
    (a := 20636698568) (b := 19145562676) (c := 18672857059)
    (x := 1822392995770805017680965) (y := 549198696897588817995378)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 265217 18672857059 512 =
      (522413960775014288882064, 18211822581) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 263169 20636698568 2560 =
      (2894005653443408124558407, 18211822581) :=
  refined_decay_energy_join (i := 263169) (m := 2048) (n := 512)
    (a := 20636698568) (b := 18672857059) (c := 18211822581)
    (x := 2371591692668393835676343) (y := 522413960775014288882064)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 265729 18211822581 512 =
      (496935531532155776118148, 17762171082) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 263169 20636698568 3072 =
      (3390941184975563900676555, 17762171082) :=
  refined_decay_energy_join (i := 263169) (m := 2560) (n := 512)
    (a := 20636698568) (b := 18211822581) (c := 17762171082)
    (x := 2894005653443408124558407) (y := 496935531532155776118148)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 266241 17762171082 512 =
      (472699699918788949487606, 17323621520) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 263169 20636698568 3584 =
      (3863640884894352850164161, 17323621520) :=
  refined_decay_energy_join (i := 263169) (m := 3072) (n := 512)
    (a := 20636698568) (b := 17762171082) (c := 17323621520)
    (x := 3390941184975563900676555) (y := 472699699918788949487606)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 266753 17323621520 512 =
      (449645863369842019371409, 16895899776) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 263169 20636698568 4096 =
      (4313286748264194869535570, 16895899776) :=
  refined_decay_energy_join (i := 263169) (m := 3584) (n := 512)
    (a := 20636698568) (b := 17323621520) (c := 16895899776)
    (x := 3863640884894352850164161) (y := 449645863369842019371409)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_48 :
    refinedDecayEnergyBlock 263169 20636698568 4096 =
      (4313286748264194869535570, 16895899776) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
