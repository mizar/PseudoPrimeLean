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
    refinedDecayEnergyBlock 267265 16895899776 512 =
      (427716375572961981858022, 16478738515) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 267777 16478738515 512 =
      (406856401380155779278975, 16071877007) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 267265 16895899776 1024 =
      (834572776953117761136997, 16071877007) :=
  refined_decay_energy_join (i := 267265) (m := 512) (n := 512)
    (a := 16895899776) (b := 16478738515) (c := 16071877007)
    (x := 427716375572961981858022) (y := 406856401380155779278975)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 268289 16071877007 512 =
      (387013780454691082152310, 15675060947) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 267265 16895899776 1536 =
      (1221586557407808843289307, 15675060947) :=
  refined_decay_energy_join (i := 267265) (m := 1024) (n := 512)
    (a := 16895899776) (b := 16071877007) (c := 15675060947)
    (x := 834572776953117761136997) (y := 387013780454691082152310)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 268801 15675060947 512 =
      (368138895737089157135243, 15288042317) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 267265 16895899776 2048 =
      (1589725453144898000424550, 15288042317) :=
  refined_decay_energy_join (i := 267265) (m := 1536) (n := 512)
    (a := 16895899776) (b := 15675060947) (c := 15288042317)
    (x := 1221586557407808843289307) (y := 368138895737089157135243)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 269313 15288042317 512 =
      (350184549930011734332814, 14910579204) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 267265 16895899776 2560 =
      (1939910003074909734757364, 14910579204) :=
  refined_decay_energy_join (i := 267265) (m := 2048) (n := 512)
    (a := 16895899776) (b := 15288042317) (c := 14910579204)
    (x := 1589725453144898000424550) (y := 350184549930011734332814)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 269825 14910579204 512 =
      (333105847565311969336979, 14542435683) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 267265 16895899776 3072 =
      (2273015850640221704094343, 14542435683) :=
  refined_decay_energy_join (i := 267265) (m := 2560) (n := 512)
    (a := 16895899776) (b := 14910579204) (c := 14542435683)
    (x := 1939910003074909734757364) (y := 333105847565311969336979)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 270337 14542435683 512 =
      (316860083434586092236161, 14183381662) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 267265 16895899776 3584 =
      (2589875934074807796330504, 14183381662) :=
  refined_decay_energy_join (i := 267265) (m := 3072) (n := 512)
    (a := 16895899776) (b := 14542435683) (c := 14183381662)
    (x := 2273015850640221704094343) (y := 316860083434586092236161)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 270849 14183381662 512 =
      (301406634768255590589892, 13833192732) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 267265 16895899776 4096 =
      (2891282568843063386920396, 13833192732) :=
  refined_decay_energy_join (i := 267265) (m := 3584) (n := 512)
    (a := 16895899776) (b := 14183381662) (c := 13833192732)
    (x := 2589875934074807796330504) (y := 301406634768255590589892)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_49 :
    refinedDecayEnergyBlock 267265 16895899776 4096 =
      (2891282568843063386920396, 13833192732) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
