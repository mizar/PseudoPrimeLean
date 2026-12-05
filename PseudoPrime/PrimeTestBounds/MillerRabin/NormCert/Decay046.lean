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
    refinedDecayEnergyBlock 254977 30786336582 512 =
      (1420068373214573159525120, 30026219228) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 255489 30026219228 512 =
      (1350810821544842189540816, 29284869226) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 254977 30786336582 1024 =
      (2770879194759415349065936, 29284869226) :=
  refined_decay_energy_join (i := 254977) (m := 512) (n := 512)
    (a := 30786336582) (b := 30026219228) (c := 29284869226)
    (x := 1420068373214573159525120) (y := 1350810821544842189540816)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 256001 29284869226 512 =
      (1284930999415261927289595, 28561823225) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 254977 30786336582 1536 =
      (4055810194174677276355531, 28561823225) :=
  refined_decay_energy_join (i := 254977) (m := 1024) (n := 512)
    (a := 30786336582) (b := 29284869226) (c := 28561823225)
    (x := 2770879194759415349065936) (y := 1284930999415261927289595)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 256513 28561823225 512 =
      (1222264174970610490459085, 27856629296) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 254977 30786336582 2048 =
      (5278074369145287766814616, 27856629296) :=
  refined_decay_energy_join (i := 254977) (m := 1536) (n := 512)
    (a := 30786336582) (b := 28561823225) (c := 27856629296)
    (x := 4055810194174677276355531) (y := 1222264174970610490459085)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 257025 27856629296 512 =
      (1162653647930740632721898, 27168846674) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 254977 30786336582 2560 =
      (6440728017076028399536514, 27168846674) :=
  refined_decay_energy_join (i := 254977) (m := 2048) (n := 512)
    (a := 30786336582) (b := 27856629296) (c := 27168846674)
    (x := 5278074369145287766814616) (y := 1162653647930740632721898)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 257537 27168846674 512 =
      (1105950360707662595280704, 26498045459) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 254977 30786336582 3072 =
      (7546678377783690994817218, 26498045459) :=
  refined_decay_energy_join (i := 254977) (m := 2560) (n := 512)
    (a := 30786336582) (b := 27168846674) (c := 26498045459)
    (x := 6440728017076028399536514) (y := 1105950360707662595280704)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 258049 26498045459 512 =
      (1052012525520942950640697, 25843806395) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 254977 30786336582 3584 =
      (8598690903304633945457915, 25843806395) :=
  refined_decay_energy_join (i := 254977) (m := 3072) (n := 512)
    (a := 30786336582) (b := 26498045459) (c := 25843806395)
    (x := 7546678377783690994817218) (y := 1052012525520942950640697)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 258561 25843806395 512 =
      (1000705269301443121015883, 25205720539) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 254977 30786336582 4096 =
      (9599396172606077066473798, 25205720539) :=
  refined_decay_energy_join (i := 254977) (m := 3584) (n := 512)
    (a := 30786336582) (b := 25843806395) (c := 25205720539)
    (x := 8598690903304633945457915) (y := 1000705269301443121015883)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_46 :
    refinedDecayEnergyBlock 254977 30786336582 4096 =
      (9599396172606077066473798, 25205720539) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
