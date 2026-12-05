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
    refinedDecayEnergyBlock 119809 22630887950154 512 =
      (767355159515499399084983364393, 22072129335684) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 120321 22072129335684 512 =
      (729930806766425373982688016120, 21527166520552) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 119809 22630887950154 1024 =
      (1497285966281924773067671380513, 21527166520552) :=
  refined_decay_energy_join (i := 119809) (m := 512) (n := 512)
    (a := 22630887950154) (b := 22072129335684) (c := 21527166520552)
    (x := 767355159515499399084983364393) (y := 729930806766425373982688016120)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 120833 21527166520552 512 =
      (694331661238601310284664526831, 20995658885273) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 119809 22630887950154 1536 =
      (2191617627520526083352335907344, 20995658885273) :=
  refined_decay_energy_join (i := 119809) (m := 1024) (n := 512)
    (a := 22630887950154) (b := 21527166520552) (c := 20995658885273)
    (x := 1497285966281924773067671380513) (y := 694331661238601310284664526831)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 121345 20995658885273 512 =
      (660468706526039979866570052536, 20477274220274) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 119809 22630887950154 2048 =
      (2852086334046566063218905959880, 20477274220274) :=
  refined_decay_energy_join (i := 119809) (m := 1536) (n := 512)
    (a := 22630887950154) (b := 20995658885273) (c := 20477274220274)
    (x := 2191617627520526083352335907344) (y := 660468706526039979866570052536)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 121857 20477274220274 512 =
      (628257267603355827658291966446, 19971688518252) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 119809 22630887950154 2560 =
      (3480343601649921890877197926326, 19971688518252) :=
  refined_decay_energy_join (i := 119809) (m := 2048) (n := 512)
    (a := 22630887950154) (b := 20477274220274) (c := 19971688518252)
    (x := 2852086334046566063218905959880) (y := 628257267603355827658291966446)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 122369 19971688518252 512 =
      (597616799094535572506365189462, 19478585771689) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 119809 22630887950154 3072 =
      (4077960400744457463383563115788, 19478585771689) :=
  refined_decay_energy_join (i := 119809) (m := 2560) (n := 512)
    (a := 22630887950154) (b := 19971688518252) (c := 19478585771689)
    (x := 3480343601649921890877197926326) (y := 597616799094535572506365189462)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 122881 19478585771689 512 =
      (568470683868840129477598261262, 18997657775337) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 119809 22630887950154 3584 =
      (4646431084613297592861161377050, 18997657775337) :=
  refined_decay_energy_join (i := 119809) (m := 3072) (n := 512)
    (a := 22630887950154) (b := 19478585771689) (c := 18997657775337)
    (x := 4077960400744457463383563115788) (y := 568470683868840129477598261262)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 123393 18997657775337 512 =
      (540746041456916981540758890932, 18528603933517) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 119809 22630887950154 4096 =
      (5187177126070214574401920267982, 18528603933517) :=
  refined_decay_energy_join (i := 119809) (m := 3584) (n := 512)
    (a := 22630887950154) (b := 18997657775337) (c := 18528603933517)
    (x := 4646431084613297592861161377050) (y := 540746041456916981540758890932)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_13 :
    refinedDecayEnergyBlock 119809 22630887950154 4096 =
      (5187177126070214574401920267982, 18528603933517) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
