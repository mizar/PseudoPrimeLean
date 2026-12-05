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
    refinedDecayEnergyBlock 107521 41236166408522 512 =
      (2547708851475621313860559793808, 40218041832080) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 108033 40218041832080 512 =
      (2423455624560034206098296598383, 39225054840998) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 107521 41236166408522 1024 =
      (4971164476035655519958856392191, 39225054840998) :=
  refined_decay_energy_join (i := 107521) (m := 512) (n := 512)
    (a := 41236166408522) (b := 40218041832080) (c := 39225054840998)
    (x := 2547708851475621313860559793808) (y := 2423455624560034206098296598383)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 108545 39225054840998 512 =
      (2305262299029010332774690543329, 38256584786078) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 107521 41236166408522 1536 =
      (7276426775064665852733546935520, 38256584786078) :=
  refined_decay_energy_join (i := 107521) (m := 1024) (n := 512)
    (a := 41236166408522) (b := 39225054840998) (c := 38256584786078)
    (x := 4971164476035655519958856392191) (y := 2305262299029010332774690543329)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 109057 38256584786078 512 =
      (2192833330006109220174312247700, 37312026342031) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 107521 41236166408522 2048 =
      (9469260105070775072907859183220, 37312026342031) :=
  refined_decay_energy_join (i := 107521) (m := 1536) (n := 512)
    (a := 41236166408522) (b := 38256584786078) (c := 37312026342031)
    (x := 7276426775064665852733546935520) (y := 2192833330006109220174312247700)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 109569 37312026342031 512 =
      (2085887586507498593559479996369, 36390789129068) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 107521 41236166408522 2560 =
      (11555147691578273666467339179589, 36390789129068) :=
  refined_decay_energy_join (i := 107521) (m := 2048) (n := 512)
    (a := 41236166408522) (b := 37312026342031) (c := 36390789129068)
    (x := 9469260105070775072907859183220) (y := 2085887586507498593559479996369)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 110081 36390789129068 512 =
      (1984157648467133283920433709176, 35492297343934) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 107521 41236166408522 3072 =
      (13539305340045406950387772888765, 35492297343934) :=
  refined_decay_energy_join (i := 107521) (m := 2560) (n := 512)
    (a := 41236166408522) (b := 36390789129068) (c := 35492297343934)
    (x := 11555147691578273666467339179589) (y := 1984157648467133283920433709176)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 110593 35492297343934 512 =
      (1887389138050530151858930746611, 34615989400015) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 107521 41236166408522 3584 =
      (15426694478095937102246703635376, 34615989400015) :=
  refined_decay_energy_join (i := 107521) (m := 3072) (n := 512)
    (a := 41236166408522) (b := 35492297343934) (c := 34615989400015)
    (x := 13539305340045406950387772888765) (y := 1887389138050530151858930746611)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 111105 34615989400015 512 =
      (1795340083578967098952527752047, 33761317576336) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 107521 41236166408522 4096 =
      (17222034561674904201199231387423, 33761317576336) :=
  refined_decay_energy_join (i := 107521) (m := 3584) (n := 512)
    (a := 41236166408522) (b := 34615989400015) (c := 33761317576336)
    (x := 15426694478095937102246703635376) (y := 1795340083578967098952527752047)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_10 :
    refinedDecayEnergyBlock 107521 41236166408522 4096 =
      (17222034561674904201199231387423, 33761317576336) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
