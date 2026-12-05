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
    refinedDecayEnergyBlock 173057 1680877025348 512 =
      (4233164166637312973966456315, 1639376023714) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 173569 1639376023714 512 =
      (4026710314017534232142479079, 1598899685467) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 173057 1680877025348 1024 =
      (8259874480654847206108935394, 1598899685467) :=
  refined_decay_energy_join (i := 173057) (m := 512) (n := 512)
    (a := 1680877025348) (b := 1639376023714) (c := 1598899685467)
    (x := 4233164166637312973966456315) (y := 4026710314017534232142479079)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 174081 1598899685467 512 =
      (3830325334607107397520769955, 1559422711560) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 173057 1680877025348 1536 =
      (12090199815261954603629705349, 1559422711560) :=
  refined_decay_energy_join (i := 173057) (m := 1024) (n := 512)
    (a := 1680877025348) (b := 1598899685467) (c := 1559422711560)
    (x := 8259874480654847206108935394) (y := 3830325334607107397520769955)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 174593 1559422711560 512 =
      (3643518163649638361938321315, 1520920427628) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 173057 1680877025348 2048 =
      (15733717978911592965568026664, 1520920427628) :=
  refined_decay_energy_join (i := 173057) (m := 1536) (n := 512)
    (a := 1680877025348) (b := 1559422711560) (c := 1520920427628)
    (x := 12090199815261954603629705349) (y := 3643518163649638361938321315)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 175105 1520920427628 512 =
      (3465821685943850725750627969, 1483368768462) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 173057 1680877025348 2560 =
      (19199539664855443691318654633, 1483368768462) :=
  refined_decay_energy_join (i := 173057) (m := 2048) (n := 512)
    (a := 1680877025348) (b := 1520920427628) (c := 1483368768462)
    (x := 15733717978911592965568026664) (y := 3465821685943850725750627969)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 175617 1483368768462 512 =
      (3296791567687663771235359217, 1446744263062) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 173057 1680877025348 3072 =
      (22496331232543107462554013850, 1446744263062) :=
  refined_decay_energy_join (i := 173057) (m := 2560) (n := 512)
    (a := 1680877025348) (b := 1483368768462) (c := 1446744263062)
    (x := 19199539664855443691318654633) (y := 3296791567687663771235359217)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 176129 1446744263062 512 =
      (3136005145604197332295706811, 1411024019930) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 173057 1680877025348 3584 =
      (25632336378147304794849720661, 1411024019930) :=
  refined_decay_energy_join (i := 173057) (m := 3072) (n := 512)
    (a := 1680877025348) (b := 1446744263062) (c := 1411024019930)
    (x := 22496331232543107462554013850) (y := 3136005145604197332295706811)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 176641 1411024019930 512 =
      (2983060369851235069495974192, 1376185712735) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 173057 1680877025348 4096 =
      (28615396747998539864345694853, 1376185712735) :=
  refined_decay_energy_join (i := 173057) (m := 3584) (n := 512)
    (a := 1680877025348) (b := 1411024019930) (c := 1376185712735)
    (x := 25632336378147304794849720661) (y := 2983060369851235069495974192)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_26 :
    refinedDecayEnergyBlock 173057 1680877025348 4096 =
      (28615396747998539864345694853, 1376185712735) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
