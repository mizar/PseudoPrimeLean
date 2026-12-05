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
    refinedDecayEnergyBlock 156673 3740860616275 512 =
      (20966999381944658873784130438, 3648498438554) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 157185 3648498438554 512 =
      (19944426755465480870060059250, 3558416691125) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 156673 3740860616275 1024 =
      (40911426137410139743844189688, 3558416691125) :=
  refined_decay_energy_join (i := 156673) (m := 512) (n := 512)
    (a := 3740860616275) (b := 3648498438554) (c := 3558416691125)
    (x := 20966999381944658873784130438) (y := 19944426755465480870060059250)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 157697 3558416691125 512 =
      (18971725584306611715974381672, 3470559069958) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 156673 3740860616275 1536 =
      (59883151721716751459818571360, 3470559069958) :=
  refined_decay_energy_join (i := 156673) (m := 1024) (n := 512)
    (a := 3740860616275) (b := 3558416691125) (c := 3470559069958)
    (x := 40911426137410139743844189688) (y := 18971725584306611715974381672)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 158209 3470559069958 512 =
      (18046463609124555715937700858, 3384870661193) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 156673 3740860616275 2048 =
      (77929615330841307175756272218, 3384870661193) :=
  refined_decay_energy_join (i := 156673) (m := 1536) (n := 512)
    (a := 3740860616275) (b := 3470559069958) (c := 3384870661193)
    (x := 59883151721716751459818571360) (y := 18046463609124555715937700858)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 158721 3384870661193 512 =
      (17166327192983213700886386778, 3301297906768) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 156673 3740860616275 2560 =
      (95095942523824520876642658996, 3301297906768) :=
  refined_decay_energy_join (i := 156673) (m := 2048) (n := 512)
    (a := 3740860616275) (b := 3384870661193) (c := 3301297906768)
    (x := 77929615330841307175756272218) (y := 17166327192983213700886386778)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 159233 3301297906768 512 =
      (16329115536375465472158949631, 3219788571018) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 156673 3740860616275 3072 =
      (111425058060199986348801608627, 3219788571018) :=
  refined_decay_energy_join (i := 156673) (m := 2560) (n := 512)
    (a := 3740860616275) (b := 3301297906768) (c := 3219788571018)
    (x := 95095942523824520876642658996) (y := 16329115536375465472158949631)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 159745 3219788571018 512 =
      (15532735174072536948920165815, 3140291707921) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 156673 3740860616275 3584 =
      (126957793234272523297721774442, 3140291707921) :=
  refined_decay_energy_join (i := 156673) (m := 3072) (n := 512)
    (a := 3740860616275) (b := 3219788571018) (c := 3140291707921)
    (x := 111425058060199986348801608627) (y := 15532735174072536948920165815)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 160257 3140291707921 512 =
      (14775194740380437796058336879, 3062757629383) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 156673 3740860616275 4096 =
      (141732987974652961093780111321, 3062757629383) :=
  refined_decay_energy_join (i := 156673) (m := 3584) (n := 512)
    (a := 3740860616275) (b := 3140291707921) (c := 3062757629383)
    (x := 126957793234272523297721774442) (y := 14775194740380437796058336879)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_22 :
    refinedDecayEnergyBlock 156673 3740860616275 4096 =
      (141732987974652961093780111321, 3062757629383) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
