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
    refinedDecayEnergyBlock 205825 339363218489 512 =
      (172553101128612451915123503, 330984310768) := by
  decide_cbv

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block1 :
    refinedDecayEnergyBlock 206337 330984310768 512 =
      (164137587078998974543456948, 322812279016) := by
  decide_cbv

private theorem through1 :
    refinedDecayEnergyBlock 205825 339363218489 1024 =
      (336690688207611426458580451, 322812279016) :=
  refined_decay_energy_join (i := 205825) (m := 512) (n := 512)
    (a := 339363218489) (b := 330984310768) (c := 322812279016)
    (x := 172553101128612451915123503) (y := 164137587078998974543456948)
    block0 block1

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block2 :
    refinedDecayEnergyBlock 206849 322812279016 512 =
      (156132502497729512714870266, 314842015454) := by
  decide_cbv

private theorem through2 :
    refinedDecayEnergyBlock 205825 339363218489 1536 =
      (492823190705340939173450717, 314842015454) :=
  refined_decay_energy_join (i := 205825) (m := 1024) (n := 512)
    (a := 339363218489) (b := 322812279016) (c := 314842015454)
    (x := 336690688207611426458580451) (y := 156132502497729512714870266)
    through1 block2

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block3 :
    refinedDecayEnergyBlock 207361 314842015454 512 =
      (148517830492332554538209703, 307068538382) := by
  decide_cbv

private theorem through3 :
    refinedDecayEnergyBlock 205825 339363218489 2048 =
      (641341021197673493711660420, 307068538382) :=
  refined_decay_energy_join (i := 205825) (m := 1536) (n := 512)
    (a := 339363218489) (b := 314842015454) (c := 307068538382)
    (x := 492823190705340939173450717) (y := 148517830492332554538209703)
    through2 block3

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block4 :
    refinedDecayEnergyBlock 207873 307068538382 512 =
      (141274530416197915723051821, 299486989147) := by
  decide_cbv

private theorem through4 :
    refinedDecayEnergyBlock 205825 339363218489 2560 =
      (782615551613871409434712241, 299486989147) :=
  refined_decay_energy_join (i := 205825) (m := 2048) (n := 512)
    (a := 339363218489) (b := 307068538382) (c := 299486989147)
    (x := 641341021197673493711660420) (y := 141274530416197915723051821)
    through3 block4

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block5 :
    refinedDecayEnergyBlock 208385 299486989147 512 =
      (134384490258142620088408536, 292092629029) := by
  decide_cbv

private theorem through5 :
    refinedDecayEnergyBlock 205825 339363218489 3072 =
      (917000041872014029523120777, 292092629029) :=
  refined_decay_energy_join (i := 205825) (m := 2560) (n := 512)
    (a := 339363218489) (b := 299486989147) (c := 292092629029)
    (x := 782615551613871409434712241) (y := 134384490258142620088408536)
    through4 block5

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block6 :
    refinedDecayEnergyBlock 208897 292092629029 512 =
      (127830481323715236198337872, 284880836320) := by
  decide_cbv

private theorem through6 :
    refinedDecayEnergyBlock 205825 339363218489 3584 =
      (1044830523195729265721458649, 284880836320) :=
  refined_decay_energy_join (i := 205825) (m := 3072) (n := 512)
    (a := 339363218489) (b := 292092629029) (c := 284880836320)
    (x := 917000041872014029523120777) (y := 127830481323715236198337872)
    through5 block6

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem block7 :
    refinedDecayEnergyBlock 209409 284880836320 512 =
      (121596115180359986116284308, 277847103404) := by
  decide_cbv

private theorem through7 :
    refinedDecayEnergyBlock 205825 339363218489 4096 =
      (1166426638376089251837742957, 277847103404) :=
  refined_decay_energy_join (i := 205825) (m := 3584) (n := 512)
    (a := 339363218489) (b := 284880836320) (c := 277847103404)
    (x := 1044830523195729265721458649) (y := 121596115180359986116284308)
    through6 block7

public section

/-- Checked energy and following height for one consecutive decay block. -/
theorem refined_decay_certificate_34 :
    refinedDecayEnergyBlock 205825 339363218489 4096 =
      (1166426638376089251837742957, 277847103404) :=
  through7

end
end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
