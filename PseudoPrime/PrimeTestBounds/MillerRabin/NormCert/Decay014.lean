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
    refinedDecayEnergyBlock 123905 18528603933517 512 =
      (514373545811059809991067334707, 18071131072318) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 124417 18071131072318 512 =
      (489287251955569988506264995990, 17624953256305) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 123905 18528603933517 1024 =
      (1003660797766629798497332330697, 17624953256305) :=
  refined_decay_energy_join (i := 123905) (m := 512) (n := 512)
    (a := 18528603933517) (b := 18071131072318) (c := 17624953256305)
    (x := 514373545811059809991067334707) (y := 489287251955569988506264995990)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 124929 17624953256305 512 =
      (465424431088190703245915209843, 17189791609822) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 123905 18528603933517 1536 =
      (1469085228854820501743247540540, 17189791609822) :=
  refined_decay_energy_join (i := 123905) (m := 1024) (n := 512)
    (a := 18528603933517) (b := 17624953256305) (c := 17189791609822)
    (x := 1003660797766629798497332330697) (y := 465424431088190703245915209843)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 125441 17189791609822 512 =
      (442725413728373497759193981260, 16765374142681) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 123905 18528603933517 2048 =
      (1911810642583193999502441521800, 16765374142681) :=
  refined_decay_energy_join (i := 123905) (m := 1536) (n := 512)
    (a := 18528603933517) (b := 17189791609822) (c := 16765374142681)
    (x := 1469085228854820501743247540540) (y := 442725413728373497759193981260)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 125953 16765374142681 512 =
      (421133440508702228789436538797, 16351435580148) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 123905 18528603933517 2560 =
      (2332944083091896228291878060597, 16351435580148) :=
  refined_decay_energy_join (i := 123905) (m := 2048) (n := 512)
    (a := 18528603933517) (b := 16765374142681) (c := 16351435580148)
    (x := 1911810642583193999502441521800) (y := 421133440508702228789436538797)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 126465 16351435580148 512 =
      (400594520249437728055976053324, 15947717197131) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 123905 18528603933517 3072 =
      (2733538603341333956347854113921, 15947717197131) :=
  refined_decay_energy_join (i := 123905) (m := 2560) (n := 512)
    (a := 18528603933517) (b := 16351435580148) (c := 15947717197131)
    (x := 2332944083091896228291878060597) (y := 400594520249437728055976053324)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 126977 15947717197131 512 =
      (381057294950993427020077511242, 15553966656504) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 123905 18528603933517 3584 =
      (3114595898292327383367931625163, 15553966656504) :=
  refined_decay_energy_join (i := 123905) (m := 3072) (n := 512)
    (a := 18528603933517) (b := 15947717197131) (c := 15553966656504)
    (x := 2733538603341333956347854113921) (y := 381057294950993427020077511242)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 127489 15553966656504 512 =
      (362472911374565239600569440438, 15169937851378) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 123905 18528603933517 4096 =
      (3477068809666892622968501065601, 15169937851378) :=
  refined_decay_energy_join (i := 123905) (m := 3584) (n := 512)
    (a := 18528603933517) (b := 15553966656504) (c := 15169937851378)
    (x := 3114595898292327383367931625163) (y := 362472911374565239600569440438)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_14 :
    refinedDecayEnergyBlock 123905 18528603933517 4096 =
      (3477068809666892622968501065601, 15169937851378) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
