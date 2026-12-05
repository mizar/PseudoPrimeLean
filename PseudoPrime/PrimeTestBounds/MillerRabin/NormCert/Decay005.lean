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
    refinedDecayEnergyBlock 87041 112091521845897 512 =
      (18825163634783090992675371791600, 109323972310096) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 87553 109323972310096 512 =
      (17907049570269462996415471805829, 106624753815826) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 87041 112091521845897 1024 =
      (36732213205052553989090843597429, 106624753815826) :=
  refined_decay_energy_join (i := 87041) (m := 512) (n := 512)
    (a := 112091521845897) (b := 109323972310096) (c := 106624753815826)
    (x := 18825163634783090992675371791600) (y := 17907049570269462996415471805829)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 88065 106624753815826 512 =
      (17033712457065711531650113389797, 103992179263646) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 87041 112091521845897 1536 =
      (53765925662118265520740956987226, 103992179263646) :=
  refined_decay_energy_join (i := 87041) (m := 1024) (n := 512)
    (a := 112091521845897) (b := 106624753815826) (c := 103992179263646)
    (x := 36732213205052553989090843597429) (y := 17033712457065711531650113389797)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 88577 103992179263646 512 =
      (16202968497486557297942099671461, 101424603208757) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 87041 112091521845897 2048 =
      (69968894159604822818683056658687, 101424603208757) :=
  refined_decay_energy_join (i := 87041) (m := 1536) (n := 512)
    (a := 112091521845897) (b := 103992179263646) (c := 101424603208757)
    (x := 53765925662118265520740956987226) (y := 16202968497486557297942099671461)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 89089 101424603208757 512 =
      (15412740398913588020383246182215, 98920420832547) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 87041 112091521845897 2560 =
      (85381634558518410839066302840902, 98920420832547) :=
  refined_decay_energy_join (i := 87041) (m := 2048) (n := 512)
    (a := 112091521845897) (b := 101424603208757) (c := 98920420832547)
    (x := 69968894159604822818683056658687) (y := 15412740398913588020383246182215)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 89601 98920420832547 512 =
      (14661052179489701224111955866021, 96478066939506) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 87041 112091521845897 3072 =
      (100042686738008112063178258706923, 96478066939506) :=
  refined_decay_energy_join (i := 87041) (m := 2560) (n := 512)
    (a := 112091521845897) (b := 98920420832547) (c := 96478066939506)
    (x := 85381634558518410839066302840902) (y := 14661052179489701224111955866021)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 90113 96478066939506 512 =
      (13946024227128725548775361777498, 94096014978951) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 87041 112091521845897 3584 =
      (113988710965136837611953620484421, 94096014978951) :=
  refined_decay_energy_join (i := 87041) (m := 3072) (n := 512)
    (a := 112091521845897) (b := 96478066939506) (c := 94096014978951)
    (x := 100042686738008112063178258706923) (y := 13946024227128725548775361777498)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 90625 94096014978951 512 =
      (13265868599508886086336782391244, 91772776090873) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 87041 112091521845897 4096 =
      (127254579564645723698290402875665, 91772776090873) :=
  refined_decay_energy_join (i := 87041) (m := 3584) (n := 512)
    (a := 112091521845897) (b := 94096014978951) (c := 91772776090873)
    (x := 113988710965136837611953620484421) (y := 13265868599508886086336782391244)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_5 :
    refinedDecayEnergyBlock 87041 112091521845897 4096 =
      (127254579564645723698290402875665, 91772776090873) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
