/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNorm
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNorm
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineDecayEnergy
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic000
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic008
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic016
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic024
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic032
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic040
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic048
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic056
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic064
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic072
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic080
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic088
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic096
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic104
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic112
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic120
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic128
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic136
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic144
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic152
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic160
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic168
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic176
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic184
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic192
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic200
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic208
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic216
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic224
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic232
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic240
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic248
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic256
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic264
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic272
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic280
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic288
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic296
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic304
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic312
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic320
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic328
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic336
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic344
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic352
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic360
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic368
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic376
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic384
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic392
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic400
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic408
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic416
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic424
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic432
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic440
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic448
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic456
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic464
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic472
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic480
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic488
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic496
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic504
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic512
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay000
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay001
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay002
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay003
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay004
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay005
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay006
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay007
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay008
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay009
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay010
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay011
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay012
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay013
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay014
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay015
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay016
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay017
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay018
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay019
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay020
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay021
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay022
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay023
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay024
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay025
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay026
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay027
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay028
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay029
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay030
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay031
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay032
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay033
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay034
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay035
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay036
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay037
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay038
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay039
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay040
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay041
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay042
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay043
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay044
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay045
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay046
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay047
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay048
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay049
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay050
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay051
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay052
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay053
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay054

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-! # Exact squared norm of the refined spline -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Exact energy over a consecutive range in the physical grid. -/
private def energyRange (start len : ℕ) : ℤ :=
  ∑ j ∈ Finset.range len,
    (2 * refinedSplineSample (start + j) ^ 2 +
      refinedSplineSample (start + j) * refinedSplineSample (start + j + 1))

/-- Checked sums concatenate without repeating any sample evaluations. -/
private theorem energy_range_join {i m n : ℕ} {x y : ℤ} (hl : energyRange i m = x)
    (hr : energyRange (i + m) n = y) : energyRange i (m + n) = x + y := by
  unfold energyRange at hl hr ⊢
  rw [Finset.sum_range_add]
  simp only [← Nat.add_assoc]
  rw [hl, hr]

/-- Sum adjacent cubic certificates over samples 1 through 9344. -/
private theorem cubic_from_1 : energyRange 1 9344 = 343848761151453993818076 := by
  have h1 :=
    energy_range_join (i := 1) (m := 1152) (n := 1024) NormCert.refined_cubic_certificate_0
      NormCert.refined_cubic_certificate_8
  have h2 :=
    energy_range_join (i := 1) (m := 2176) (n := 1024) h1 NormCert.refined_cubic_certificate_16
  have h3 :=
    energy_range_join (i := 3201) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_24
      NormCert.refined_cubic_certificate_32
  have h4 := energy_range_join h2 h3
  have h5 :=
    energy_range_join (i := 5249) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_40
      NormCert.refined_cubic_certificate_48
  have h6 :=
    energy_range_join (i := 7297) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_56
      NormCert.refined_cubic_certificate_64
  have h7 := energy_range_join h5 h6
  have h8 := energy_range_join h4 h7
  exact h8

/-- Sum adjacent cubic certificates over samples 9345 through 17536. -/
private theorem cubic_from_9345 : energyRange 9345 8192 = 26987950793146984722986971267 := by
  have h1 :=
    energy_range_join (i := 9345) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_72
      NormCert.refined_cubic_certificate_80
  have h2 :=
    energy_range_join (i := 11393) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_88
      NormCert.refined_cubic_certificate_96
  have h3 := energy_range_join h1 h2
  have h4 :=
    energy_range_join (i := 13441) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_104
      NormCert.refined_cubic_certificate_112
  have h5 :=
    energy_range_join (i := 15489) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_120
      NormCert.refined_cubic_certificate_128
  have h6 := energy_range_join h4 h5
  have h7 := energy_range_join h3 h6
  exact h7

/-- Sum adjacent cubic certificates over samples 17537 through 25728. -/
private theorem cubic_from_17537 : energyRange 17537 8192 = 514547811568142400061662338251315 := by
  have h1 :=
    energy_range_join (i := 17537) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_136
      NormCert.refined_cubic_certificate_144
  have h2 :=
    energy_range_join (i := 19585) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_152
      NormCert.refined_cubic_certificate_160
  have h3 := energy_range_join h1 h2
  have h4 :=
    energy_range_join (i := 21633) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_168
      NormCert.refined_cubic_certificate_176
  have h5 :=
    energy_range_join (i := 23681) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_184
      NormCert.refined_cubic_certificate_192
  have h6 := energy_range_join h4 h5
  have h7 := energy_range_join h3 h6
  exact h7

/-- Sum adjacent cubic certificates over samples 25729 through 33920. -/
private theorem cubic_from_25729 :
    energyRange 25729 8192 = 11025585061105064248140697976483337 := by
  have h1 :=
    energy_range_join (i := 25729) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_200
      NormCert.refined_cubic_certificate_208
  have h2 :=
    energy_range_join (i := 27777) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_216
      NormCert.refined_cubic_certificate_224
  have h3 := energy_range_join h1 h2
  have h4 :=
    energy_range_join (i := 29825) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_232
      NormCert.refined_cubic_certificate_240
  have h5 :=
    energy_range_join (i := 31873) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_248
      NormCert.refined_cubic_certificate_256
  have h6 := energy_range_join h4 h5
  have h7 := energy_range_join h3 h6
  exact h7

/-- Sum adjacent cubic certificates over samples 33921 through 42112. -/
private theorem cubic_from_33921 :
    energyRange 33921 8192 = 23226094946658159467016067101535351 := by
  have h1 :=
    energy_range_join (i := 33921) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_264
      NormCert.refined_cubic_certificate_272
  have h2 :=
    energy_range_join (i := 35969) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_280
      NormCert.refined_cubic_certificate_288
  have h3 := energy_range_join h1 h2
  have h4 :=
    energy_range_join (i := 38017) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_296
      NormCert.refined_cubic_certificate_304
  have h5 :=
    energy_range_join (i := 40065) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_312
      NormCert.refined_cubic_certificate_320
  have h6 := energy_range_join h4 h5
  have h7 := energy_range_join h3 h6
  exact h7

/-- Sum adjacent cubic certificates over samples 42113 through 50304. -/
private theorem cubic_from_42113 :
    energyRange 42113 8192 = 16906877649240953708370037051627583 := by
  have h1 :=
    energy_range_join (i := 42113) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_328
      NormCert.refined_cubic_certificate_336
  have h2 :=
    energy_range_join (i := 44161) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_344
      NormCert.refined_cubic_certificate_352
  have h3 := energy_range_join h1 h2
  have h4 :=
    energy_range_join (i := 46209) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_360
      NormCert.refined_cubic_certificate_368
  have h5 :=
    energy_range_join (i := 48257) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_376
      NormCert.refined_cubic_certificate_384
  have h6 := energy_range_join h4 h5
  have h7 := energy_range_join h3 h6
  exact h7

/-- Sum adjacent cubic certificates over samples 50305 through 58496. -/
private theorem cubic_from_50305 : energyRange 50305 8192 = 7681647917920264879564384034708057 := by
  have h1 :=
    energy_range_join (i := 50305) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_392
      NormCert.refined_cubic_certificate_400
  have h2 :=
    energy_range_join (i := 52353) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_408
      NormCert.refined_cubic_certificate_416
  have h3 := energy_range_join h1 h2
  have h4 :=
    energy_range_join (i := 54401) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_424
      NormCert.refined_cubic_certificate_432
  have h5 :=
    energy_range_join (i := 56449) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_440
      NormCert.refined_cubic_certificate_448
  have h6 := energy_range_join h4 h5
  have h7 := energy_range_join h3 h6
  exact h7

/-- Sum adjacent cubic certificates over samples 58497 through 66560. -/
private theorem cubic_from_58497 : energyRange 58497 8064 = 3416574464359950964485059727475496 := by
  have h1 :=
    energy_range_join (i := 58497) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_456
      NormCert.refined_cubic_certificate_464
  have h2 :=
    energy_range_join (i := 60545) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_472
      NormCert.refined_cubic_certificate_480
  have h3 := energy_range_join h1 h2
  have h4 :=
    energy_range_join (i := 62593) (m := 1024) (n := 1024) NormCert.refined_cubic_certificate_488
      NormCert.refined_cubic_certificate_496
  have h5 :=
    energy_range_join (i := 64641) (m := 1024) (n := 896) NormCert.refined_cubic_certificate_504
      NormCert.refined_cubic_certificate_512
  have h6 := energy_range_join h4 h5
  have h7 := energy_range_join h3 h6
  exact h7

/-- Sum the first 33 cubic certificates through sample 33920. -/
private theorem cubic_prefix : energyRange 1 33920 = 11540159860967848556338537295523995 := by
  have h1 := energy_range_join cubic_from_1 cubic_from_9345
  have h2 := energy_range_join cubic_from_17537 cubic_from_25729
  have h3 := energy_range_join h1 h2
  exact h3

/-- Extend the checked cubic prefix through the final interpolation piece. -/
private theorem cubic_total : energyRange 1 66560 = 62771354839147177575774085210870482 := by
  have h1 := energy_range_join cubic_prefix cubic_from_33921
  have h2 := energy_range_join h1 cubic_from_42113
  have h3 := energy_range_join cubic_from_50305 cubic_from_58497
  have h4 := energy_range_join h2 h3
  exact h4

/-- Join decay certificates from sample 66561 to 95233, retaining the final height. -/
private theorem decay_from_66561 :
    refinedDecayEnergyBlock 66561 304696347018533 28672 =
      (2678695044859329013009194537376473, 75137194077927) := by
  have h1 :=
    refined_decay_energy_join (i := 66561) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_0 NormCert.refined_decay_certificate_1
  have h2 :=
    refined_decay_energy_join (i := 74753) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_2 NormCert.refined_decay_certificate_3
  have h3 := refined_decay_energy_join h1 h2
  have h4 :=
    refined_decay_energy_join (i := 82945) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_4 NormCert.refined_decay_certificate_5
  have h5 :=
    refined_decay_energy_join (i := 82945) (m := 8192) (n := 4096) h4
      NormCert.refined_decay_certificate_6
  have h6 := refined_decay_energy_join h3 h5
  exact h6

/-- Join decay certificates from sample 95233 to 123905, retaining the final height. -/
private theorem decay_from_95233 :
    refinedDecayEnergyBlock 95233 75137194077927 28672 =
      (162891613340871732713390004222487, 18528603933517) := by
  have h1 :=
    refined_decay_energy_join (i := 95233) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_7 NormCert.refined_decay_certificate_8
  have h2 :=
    refined_decay_energy_join (i := 103425) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_9 NormCert.refined_decay_certificate_10
  have h3 := refined_decay_energy_join h1 h2
  have h4 :=
    refined_decay_energy_join (i := 111617) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_11 NormCert.refined_decay_certificate_12
  have h5 :=
    refined_decay_energy_join (i := 111617) (m := 8192) (n := 4096) h4
      NormCert.refined_decay_certificate_13
  have h6 := refined_decay_energy_join h3 h5
  exact h6

/-- Join decay certificates from sample 123905 to 152577, retaining the final height. -/
private theorem decay_from_123905 :
    refinedDecayEnergyBlock 123905 18528603933517 28672 =
      (9905449202848000000145054620005, 4569097474785) := by
  have h1 :=
    refined_decay_energy_join (i := 123905) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_14 NormCert.refined_decay_certificate_15
  have h2 :=
    refined_decay_energy_join (i := 132097) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_16 NormCert.refined_decay_certificate_17
  have h3 := refined_decay_energy_join h1 h2
  have h4 :=
    refined_decay_energy_join (i := 140289) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_18 NormCert.refined_decay_certificate_19
  have h5 :=
    refined_decay_energy_join (i := 140289) (m := 8192) (n := 4096) h4
      NormCert.refined_decay_certificate_20
  have h6 := refined_decay_energy_join h3 h5
  exact h6

/-- Join decay certificates from sample 152577 to 181249, retaining the final height. -/
private theorem decay_from_152577 :
    refinedDecayEnergyBlock 152577 4569097474785 28672 =
      (602350986012871638656149122676, 1126725564904) := by
  have h1 :=
    refined_decay_energy_join (i := 152577) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_21 NormCert.refined_decay_certificate_22
  have h2 :=
    refined_decay_energy_join (i := 160769) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_23 NormCert.refined_decay_certificate_24
  have h3 := refined_decay_energy_join h1 h2
  have h4 :=
    refined_decay_energy_join (i := 168961) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_25 NormCert.refined_decay_certificate_26
  have h5 :=
    refined_decay_energy_join (i := 168961) (m := 8192) (n := 4096) h4
      NormCert.refined_decay_certificate_27
  have h6 := refined_decay_energy_join h3 h5
  exact h6

/-- Join decay certificates from sample 181249 to 209921, retaining the final height. -/
private theorem decay_from_181249 :
    refinedDecayEnergyBlock 181249 1126725564904 28672 =
      (36629001159407044908327725986, 277847103404) := by
  have h1 :=
    refined_decay_energy_join (i := 181249) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_28 NormCert.refined_decay_certificate_29
  have h2 :=
    refined_decay_energy_join (i := 189441) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_30 NormCert.refined_decay_certificate_31
  have h3 := refined_decay_energy_join h1 h2
  have h4 :=
    refined_decay_energy_join (i := 197633) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_32 NormCert.refined_decay_certificate_33
  have h5 :=
    refined_decay_energy_join (i := 197633) (m := 8192) (n := 4096) h4
      NormCert.refined_decay_certificate_34
  have h6 := refined_decay_energy_join h3 h5
  exact h6

/-- Join decay certificates from sample 209921 to 238593, retaining the final height. -/
private theorem decay_from_209921 :
    refinedDecayEnergyBlock 209921 277847103404 28672 =
      (2227411852687320337852464376, 68516252112) := by
  have h1 :=
    refined_decay_energy_join (i := 209921) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_35 NormCert.refined_decay_certificate_36
  have h2 :=
    refined_decay_energy_join (i := 218113) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_37 NormCert.refined_decay_certificate_38
  have h3 := refined_decay_energy_join h1 h2
  have h4 :=
    refined_decay_energy_join (i := 226305) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_39 NormCert.refined_decay_certificate_40
  have h5 :=
    refined_decay_energy_join (i := 226305) (m := 8192) (n := 4096) h4
      NormCert.refined_decay_certificate_41
  have h6 := refined_decay_energy_join h3 h5
  exact h6

/-- Join decay certificates from sample 238593 to 267265, retaining the final height. -/
private theorem decay_from_238593 :
    refinedDecayEnergyBlock 238593 68516252112 28672 =
      (135449054166788501601436372, 16895899776) := by
  have h1 :=
    refined_decay_energy_join (i := 238593) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_42 NormCert.refined_decay_certificate_43
  have h2 :=
    refined_decay_energy_join (i := 246785) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_44 NormCert.refined_decay_certificate_45
  have h3 := refined_decay_energy_join h1 h2
  have h4 :=
    refined_decay_energy_join (i := 254977) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_46 NormCert.refined_decay_certificate_47
  have h5 :=
    refined_decay_energy_join (i := 254977) (m := 8192) (n := 4096) h4
      NormCert.refined_decay_certificate_48
  have h6 := refined_decay_energy_join h3 h5
  exact h6

/-- Join decay certificates from sample 267265 to 287745, retaining the final height. -/
private theorem decay_from_267265 :
    refinedDecayEnergyBlock 267265 16895899776 20480 = (7583081710985985556523109, 6215654177) := by
  have h1 :=
    refined_decay_energy_join (i := 267265) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_49 NormCert.refined_decay_certificate_50
  have h2 :=
    refined_decay_energy_join (i := 267265) (m := 8192) (n := 4096) h1
      NormCert.refined_decay_certificate_51
  have h3 :=
    refined_decay_energy_join (i := 279553) (m := 4096) (n := 4096)
      NormCert.refined_decay_certificate_52 NormCert.refined_decay_certificate_53
  have h4 := refined_decay_energy_join h2 h3
  exact h4

/-- Join the first 28 decay certificates and keep the height at sample 181249. -/
private theorem decay_prefix :
    refinedDecayEnergyBlock 66561 304696347018533 114688 =
      (2852094458389061617361385745341641, 1126725564904) := by
  have h1 := refined_decay_energy_join decay_from_66561 decay_from_95233
  have h2 := refined_decay_energy_join decay_from_123905 decay_from_152577
  have h3 := refined_decay_energy_join h1 h2
  exact h3

/-- Extend the decay prefix to the starting height of the last certificate at sample 287745. -/
private theorem decay_before_final :
    refinedDecayEnergyBlock 66561 304696347018533 221184 =
      (2852133457834209589501119083491484, 6215654177) := by
  have h1 := refined_decay_energy_join decay_prefix decay_from_181249
  have h2 := refined_decay_energy_join h1 decay_from_209921
  have h3 := refined_decay_energy_join decay_from_238593 decay_from_267265
  have h4 := refined_decay_energy_join h2 h3
  exact h4

/-- Add the final decay block, which ends at the declared zero sample. -/
private theorem decay_total :
    refinedDecayEnergyBlock 66561 304696347018533 222719 =
      (2852133457999400328060390660011604, 0) := by
  have h1 :=
    refined_decay_energy_join (i := 66561) (m := 221184) (n := 1535) decay_before_final
      NormCert.refined_decay_certificate_54
  exact h1

public section

/-- The checked decay prefix identifies the initial height of the final
decay block without reevaluating the preceding recurrence. -/
theorem refined_last_decay_start : refinedSplineSample 287745 = 6215654177 := by
  have hd := decay_before_final
  unfold refinedDecayEnergyBlock at hd
  have h := refined_energy_block_eq 66561 221184
  rw [refined_decay_energy_start, hd] at h
  simpa only [Nat.reduceAdd] using (congrArg Prod.snd h).symm

/-- Exact squared norm from the certified cubic samples and certified
rounded decay recurrence. -/
theorem refined_spline_norm_exact :
    (∫ u : ℝ, refinedSplineLinear u ^ 2) =
      10937248049524429650639079311813681 / 5120000000000000000000000000000000 := by
  have h := refined_decay_energy_eq 66561 222719
  rw [refined_decay_energy_start, decay_total] at h
  have hd : energyRange 66561 222719 = 2852133457999400328060390660011604 := h.symm
  have he : refinedSplineEnergy = 65623488297146577903834475870882086 := by
    have hu := energy_range_join (i := 1) (m := 66560) (n := 222719) cubic_total hd
    have hsum : refinedSplineEnergy = energyRange 1 289279 := by
      unfold refinedSplineEnergy energyRange
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp only [Nat.add_comm 1 i, Nat.add_assoc, Nat.reduceAdd]
    rw [hsum]
    exact hu
  rw [refined_spline_norm_energy, he]
  norm_num only [Int.cast_ofNat]

end

end PseudoPrime.PrimeTestBounds.MillerRabin
