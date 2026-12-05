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
    refinedDecayEnergyBlock 177153 1376185712735 512 =
      (2837574798835743952358455398, 1342207566414) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 177665 1342207566414 512 =
      (2699184642824504886113321493, 1309068343512) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 177153 1376185712735 1024 =
      (5536759441660248838471776891, 1309068343512) :=
  refined_decay_energy_join (i := 177153) (m := 512) (n := 512)
    (a := 1376185712735) (b := 1342207566414) (c := 1309068343512)
    (x := 2837574798835743952358455398) (y := 2699184642824504886113321493)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 178177 1309068343512 512 =
      (2567543854364096819512571742, 1276747330939) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 177153 1376185712735 1536 =
      (8104303296024345657984348633, 1276747330939) :=
  refined_decay_energy_join (i := 177153) (m := 1024) (n := 512)
    (a := 1376185712735) (b := 1309068343512) (c := 1276747330939)
    (x := 5536759441660248838471776891) (y := 2567543854364096819512571742)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 178689 1276747330939 512 =
      (2442323262946017836028224962, 1245224327016) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 177153 1376185712735 2048 =
      (10546626558970363494012573595, 1245224327016) :=
  refined_decay_energy_join (i := 177153) (m := 1536) (n := 512)
    (a := 1376185712735) (b := 1276747330939) (c := 1245224327016)
    (x := 8104303296024345657984348633) (y := 2442323262946017836028224962)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 179201 1245224327016 512 =
      (2323209751838051729090214483, 1214479628835) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 177153 1376185712735 2560 =
      (12869836310808415223102788078, 1214479628835) :=
  refined_decay_energy_join (i := 177153) (m := 2048) (n := 512)
    (a := 1376185712735) (b := 1245224327016) (c := 1214479628835)
    (x := 10546626558970363494012573595) (y := 2323209751838051729090214483)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 179713 1214479628835 512 =
      (2209905475209124297416949115, 1184494019954) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 177153 1376185712735 3072 =
      (15079741786017539520519737193, 1184494019954) :=
  refined_decay_energy_join (i := 177153) (m := 2560) (n := 512)
    (a := 1376185712735) (b := 1214479628835) (c := 1184494019954)
    (x := 12869836310808415223102788078) (y := 2209905475209124297416949115)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 180225 1184494019954 512 =
      (2102127113365898990904359375, 1155248758393) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 177153 1376185712735 3584 =
      (17181868899383438511424096568, 1155248758393) :=
  refined_decay_energy_join (i := 177153) (m := 3072) (n := 512)
    (a := 1376185712735) (b := 1184494019954) (c := 1155248758393)
    (x := 15079741786017539520519737193) (y := 2102127113365898990904359375)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 180737 1155248758393 512 =
      (1999605164238631433724077964, 1126725564904) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 177153 1376185712735 4096 =
      (19181474063622069945148174532, 1126725564904) :=
  refined_decay_energy_join (i := 177153) (m := 3584) (n := 512)
    (a := 1376185712735) (b := 1155248758393) (c := 1126725564904)
    (x := 17181868899383438511424096568) (y := 1999605164238631433724077964)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_27 :
    refinedDecayEnergyBlock 177153 1376185712735 4096 =
      (19181474063622069945148174532, 1126725564904) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
