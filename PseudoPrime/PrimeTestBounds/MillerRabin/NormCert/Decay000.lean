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
    refinedDecayEnergyBlock 66561 304696347018533 512 =
      (139100190224217613594007858125393, 297173367404522) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 67073 297173367404522 512 =
      (132316193893603714964932007064954, 289836130819021) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 66561 304696347018533 1024 =
      (271416384117821328558939865190347, 289836130819021) :=
  refined_decay_energy_join (i := 66561) (m := 512) (n := 512)
    (a := 304696347018533) (b := 297173367404522) (c := 289836130819021)
    (x := 139100190224217613594007858125393) (y := 132316193893603714964932007064954)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 67585 289836130819021 512 =
      (125863056968289675572792341251677, 282680051250335) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 66561 304696347018533 1536 =
      (397279441086111004131732206442024, 282680051250335) :=
  refined_decay_energy_join (i := 66561) (m := 1024) (n := 512)
    (a := 304696347018533) (b := 289836130819021) (c := 282680051250335)
    (x := 271416384117821328558939865190347) (y := 125863056968289675572792341251677)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 68097 282680051250335 512 =
      (119724643244660284087761666472824, 275700655915759) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 66561 304696347018533 2048 =
      (517004084330771288219493872914848, 275700655915759) :=
  refined_decay_energy_join (i := 66561) (m := 1536) (n := 512)
    (a := 304696347018533) (b := 282680051250335) (c := 275700655915759)
    (x := 397279441086111004131732206442024) (y := 119724643244660284087761666472824)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 68609 275700655915759 512 =
      (113885603491040301271398013113987, 268893582466016) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 66561 304696347018533 2560 =
      (630889687821811589490891886028835, 268893582466016) :=
  refined_decay_energy_join (i := 66561) (m := 2048) (n := 512)
    (a := 304696347018533) (b := 275700655915759) (c := 268893582466016)
    (x := 517004084330771288219493872914848) (y := 113885603491040301271398013113987)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 69121 268893582466016 512 =
      (108331337066622538538326604453414, 262254576258611) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 66561 304696347018533 3072 =
      (739221024888434128029218490482249, 262254576258611) :=
  refined_decay_energy_join (i := 66561) (m := 2560) (n := 512)
    (a := 304696347018533) (b := 268893582466016) (c := 262254576258611)
    (x := 630889687821811589490891886028835) (y := 108331337066622538538326604453414)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 69633 262254576258611 512 =
      (103047955412250704103465766285899, 255779487698539) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 66561 304696347018533 3584 =
      (842268980300684832132684256768148, 255779487698539) :=
  refined_decay_energy_join (i := 66561) (m := 3072) (n := 512)
    (a := 304696347018533) (b := 262254576258611) (c := 255779487698539)
    (x := 739221024888434128029218490482249) (y := 103047955412250704103465766285899)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 70145 255779487698539 512 =
      (98022247321792390566447661333334, 249464269644671) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 66561 304696347018533 4096 =
      (940291227622477222699131918101482, 249464269644671) :=
  refined_decay_energy_join (i := 66561) (m := 3584) (n := 512)
    (a := 304696347018533) (b := 255779487698539) (c := 249464269644671)
    (x := 842268980300684832132684256768148) (y := 98022247321792390566447661333334)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_0 :
    refinedDecayEnergyBlock 66561 304696347018533 4096 =
      (940291227622477222699131918101482, 249464269644671) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
