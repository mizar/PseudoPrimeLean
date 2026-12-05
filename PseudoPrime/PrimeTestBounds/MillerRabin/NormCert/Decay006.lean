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
    refinedDecayEnergyBlock 91137 91772776090873 512 =
      (12618884553286058983075715566750, 89506898175343) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 91649 89506898175343 512 =
      (12003454291345273153484120348700, 87296964984897) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 91137 91772776090873 1024 =
      (24622338844631332136559835915450, 87296964984897) :=
  refined_decay_energy_join (i := 91137) (m := 512) (n := 512)
    (a := 91772776090873) (b := 89506898175343) (c := 87296964984897)
    (x := 12618884553286058983075715566750) (y := 12003454291345273153484120348700)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 92161 87296964984897 512 =
      (11418038917464648950191885846705, 85141595239328) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 91137 91772776090873 1536 =
      (36040377762095981086751721762155, 85141595239328) :=
  refined_decay_energy_join (i := 91137) (m := 1024) (n := 512)
    (a := 91772776090873) (b := 87296964984897) (c := 85141595239328)
    (x := 24622338844631332136559835915450) (y := 11418038917464648950191885846705)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 92673 85141595239328 512 =
      (10861174588277917878663187632642, 83039441762414) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 91137 91772776090873 2048 =
      (46901552350373898965414909394797, 83039441762414) :=
  refined_decay_energy_join (i := 91137) (m := 1536) (n := 512)
    (a := 91772776090873) (b := 85141595239328) (c := 83039441762414)
    (x := 36040377762095981086751721762155) (y := 10861174588277917878663187632642)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 93185 83039441762414 512 =
      (10331468852906352128600555058879, 80989190639772) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 91137 91772776090873 2560 =
      (57233021203280251094015464453676, 80989190639772) :=
  refined_decay_energy_join (i := 91137) (m := 2048) (n := 512)
    (a := 91772776090873) (b := 83039441762414) (c := 80989190639772)
    (x := 46901552350373898965414909394797) (y := 10331468852906352128600555058879)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 93697 80989190639772 512 =
      (9827597171097050444081615965293, 78989560397719) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 91137 91772776090873 3072 =
      (67060618374377301538097080418969, 78989560397719) :=
  refined_decay_energy_join (i := 91137) (m := 2560) (n := 512)
    (a := 91772776090873) (b := 80989190639772) (c := 78989560397719)
    (x := 57233021203280251094015464453676) (y := 9827597171097050444081615965293)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 94209 78989560397719 512 =
      (9348299601192982380881509237133, 77039301202268) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 91137 91772776090873 3584 =
      (76408917975570283918978589656102, 77039301202268) :=
  refined_decay_energy_join (i := 91137) (m := 3072) (n := 512)
    (a := 91772776090873) (b := 78989560397719) (c := 77039301202268)
    (x := 67060618374377301538097080418969) (y := 9348299601192982380881509237133)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 94721 77039301202268 512 =
      (8892377649612603952275764608438, 75137194077927) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 91137 91772776090873 4096 =
      (85301295625182887871254354264540, 75137194077927) :=
  refined_decay_energy_join (i := 91137) (m := 3584) (n := 512)
    (a := 91772776090873) (b := 77039301202268) (c := 75137194077927)
    (x := 76408917975570283918978589656102) (y := 8892377649612603952275764608438)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_6 :
    refinedDecayEnergyBlock 91137 91772776090873 4096 =
      (85301295625182887871254354264540, 75137194077927) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
