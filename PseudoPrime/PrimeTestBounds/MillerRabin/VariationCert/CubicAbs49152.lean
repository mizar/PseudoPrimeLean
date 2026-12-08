/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFourierAbsCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFourierAbsCertificate

/-! # Checked bounds for a cubic spline interval -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert

/-- Check the partition between grid indices 49152 and 49664. -/
private theorem check49152 :
    let p := refinedAbsBlock 49152 (refinedSplineSample 49152) 512
    p.1 ≤ 17540774112141 ∧ p.2.1 ≤ 721601560610536937 := by
  exact
    refined_cubic_check_sound (i := 49152) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 49664 and 50176. -/
private theorem check49664 :
    let p := refinedAbsBlock 49664 (refinedSplineSample 49664) 512
    p.1 ≤ 17031882440794 ∧ p.2.1 ≤ 703876009344902472 := by
  exact
    refined_cubic_check_sound (i := 49664) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 50176 and 50688. -/
private theorem check50176 :
    let p := refinedAbsBlock 50176 (refinedSplineSample 50176) 512
    p.1 ≤ 16607410998194 ∧ p.2.1 ≤ 686632115285220372 := by
  exact
    refined_cubic_check_sound (i := 50176) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 50688 and 51200. -/
private theorem check50688 :
    let p := refinedAbsBlock 50688 (refinedSplineSample 50688) 512
    p.1 ≤ 16238507319272 ∧ p.2.1 ≤ 669794863376319600 := by
  exact
    refined_cubic_check_sound (i := 50688) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 51200 and 51712. -/
private theorem check51200 :
    let p := refinedAbsBlock 51200 (refinedSplineSample 51200) 512
    p.1 ≤ 15888456535944 ∧ p.2.1 ≤ 653323993777349346 := by
  exact
    refined_cubic_check_sound (i := 51200) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 51712 and 52224. -/
private theorem check51712 :
    let p := refinedAbsBlock 51712 (refinedSplineSample 51712) 512
    p.1 ≤ 15530386122567 ∧ p.2.1 ≤ 637213675495939510 := by
  exact
    refined_cubic_check_sound (i := 51712) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 52224 and 52736. -/
private theorem check52224 :
    let p := refinedAbsBlock 52224 (refinedSplineSample 52224) 512
    p.1 ≤ 15156359796279 ∧ p.2.1 ≤ 621477320595400158 := by
  exact
    refined_cubic_check_sound (i := 52224) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 52736 and 53248. -/
private theorem check52736 :
    let p := refinedAbsBlock 52736 (refinedSplineSample 52736) 512
    p.1 ≤ 14775654175692 ∧ p.2.1 ≤ 606128266298205957 := by
  exact
    refined_cubic_check_sound (i := 52736) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 53248 and 53760. -/
private theorem check53248 :
    let p := refinedAbsBlock 53248 (refinedSplineSample 53248) 512
    p.1 ≤ 14403104806449 ∧ p.2.1 ≤ 591166407635806489 := by
  exact
    refined_cubic_check_sound (i := 53248) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 53760 and 54272. -/
private theorem check53760 :
    let p := refinedAbsBlock 53760 (refinedSplineSample 53760) 512
    p.1 ≤ 14045676117404 ∧ p.2.1 ≤ 576579412182937804 := by
  exact
    refined_cubic_check_sound (i := 53760) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 54272 and 54784. -/
private theorem check54272 :
    let p := refinedAbsBlock 54272 (refinedSplineSample 54272) 512
    p.1 ≤ 13702196124799 ∧ p.2.1 ≤ 562351866785400053 := by
  exact
    refined_cubic_check_sound (i := 54272) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 54784 and 55296. -/
private theorem check54784 :
    let p := refinedAbsBlock 54784 (refinedSplineSample 54784) 512
    p.1 ≤ 13367931445193 ∧ p.2.1 ≤ 548471450513650027 := by
  exact
    refined_cubic_check_sound (i := 54784) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 55296 and 55808. -/
private theorem check55296 :
    let p := refinedAbsBlock 55296 (refinedSplineSample 55296) 512
    p.1 ≤ 13039126250108 ∧ p.2.1 ≤ 534930757633806896 := by
  exact
    refined_cubic_check_sound (i := 55296) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 55808 and 56320. -/
private theorem check55808 :
    let p := refinedAbsBlock 55808 (refinedSplineSample 55808) 512
    p.1 ≤ 12716512366990 ∧ p.2.1 ≤ 521724151936928660 := by
  exact
    refined_cubic_check_sound (i := 55808) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 56320 and 56832. -/
private theorem check56320 :
    let p := refinedAbsBlock 56320 (refinedSplineSample 56320) 512
    p.1 ≤ 12402082942303 ∧ p.2.1 ≤ 508844396026767322 := by
  exact
    refined_cubic_check_sound (i := 56320) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 56832 and 57344. -/
private theorem check56832 :
    let p := refinedAbsBlock 56832 (refinedSplineSample 56832) 512
    p.1 ≤ 12096909412254 ∧ p.2.1 ≤ 496282434852099713 := by
  exact
    refined_cubic_check_sound (i := 56832) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Combine the checked bounds for grid indices 49152 through 50176. -/
private theorem abs_bound_4915249152_50176 :
    let p := refinedAbsBlock 49152 (refinedSplineSample 49152) 1024
    p.1 ≤ 34572656552935 ∧ p.2.1 ≤ 1425477569955439409 := by
  exact
    refined_abs_bounds_join (i := 49152) (m := 512) (j := 49664) (n := 512) (l := 1024) (v₁ :=
      17540774112141) (s₁ := 721601560610536937) (v₂ := 17031882440794) (s₂ := 703876009344902472)
      (by decide) (by decide) (by decide) (by decide) check49152 check49664

/-- Combine the checked bounds for grid indices 50176 through 51200. -/
private theorem abs_bound_4915250176_51200 :
    let p := refinedAbsBlock 50176 (refinedSplineSample 50176) 1024
    p.1 ≤ 32845918317466 ∧ p.2.1 ≤ 1356426978661539972 := by
  exact
    refined_abs_bounds_join (i := 50176) (m := 512) (j := 50688) (n := 512) (l := 1024) (v₁ :=
      16607410998194) (s₁ := 686632115285220372) (v₂ := 16238507319272) (s₂ := 669794863376319600)
      (by decide) (by decide) (by decide) (by decide) check50176 check50688

/-- Combine the checked bounds for grid indices 49152 through 51200. -/
private theorem abs_bound_4915249152_51200 :
    let p := refinedAbsBlock 49152 (refinedSplineSample 49152) 2048
    p.1 ≤ 67418574870401 ∧ p.2.1 ≤ 2781904548616979381 := by
  exact
    refined_abs_bounds_join (i := 49152) (m := 1024) (j := 50176) (n := 1024) (l := 2048) (v₁ :=
      34572656552935) (s₁ := 1425477569955439409) (v₂ := 32845918317466) (s₂ := 1356426978661539972)
      (by decide) (by decide) (by decide) (by decide) abs_bound_4915249152_50176
      abs_bound_4915250176_51200

/-- Combine the checked bounds for grid indices 51200 through 52224. -/
private theorem abs_bound_4915251200_52224 :
    let p := refinedAbsBlock 51200 (refinedSplineSample 51200) 1024
    p.1 ≤ 31418842658511 ∧ p.2.1 ≤ 1290537669273288856 := by
  exact
    refined_abs_bounds_join (i := 51200) (m := 512) (j := 51712) (n := 512) (l := 1024) (v₁ :=
      15888456535944) (s₁ := 653323993777349346) (v₂ := 15530386122567) (s₂ := 637213675495939510)
      (by decide) (by decide) (by decide) (by decide) check51200 check51712

/-- Combine the checked bounds for grid indices 52224 through 53248. -/
private theorem abs_bound_4915252224_53248 :
    let p := refinedAbsBlock 52224 (refinedSplineSample 52224) 1024
    p.1 ≤ 29932013971971 ∧ p.2.1 ≤ 1227605586893606115 := by
  exact
    refined_abs_bounds_join (i := 52224) (m := 512) (j := 52736) (n := 512) (l := 1024) (v₁ :=
      15156359796279) (s₁ := 621477320595400158) (v₂ := 14775654175692) (s₂ := 606128266298205957)
      (by decide) (by decide) (by decide) (by decide) check52224 check52736

/-- Combine the checked bounds for grid indices 51200 through 53248. -/
private theorem abs_bound_4915251200_53248 :
    let p := refinedAbsBlock 51200 (refinedSplineSample 51200) 2048
    p.1 ≤ 61350856630482 ∧ p.2.1 ≤ 2518143256166894971 := by
  exact
    refined_abs_bounds_join (i := 51200) (m := 1024) (j := 52224) (n := 1024) (l := 2048) (v₁ :=
      31418842658511) (s₁ := 1290537669273288856) (v₂ := 29932013971971) (s₂ := 1227605586893606115)
      (by decide) (by decide) (by decide) (by decide) abs_bound_4915251200_52224
      abs_bound_4915252224_53248

/-- Combine the checked bounds for grid indices 49152 through 53248. -/
private theorem abs_bound_4915249152_53248 :
    let p := refinedAbsBlock 49152 (refinedSplineSample 49152) 4096
    p.1 ≤ 128769431500883 ∧ p.2.1 ≤ 5300047804783874352 := by
  exact
    refined_abs_bounds_join (i := 49152) (m := 2048) (j := 51200) (n := 2048) (l := 4096) (v₁ :=
      67418574870401) (s₁ := 2781904548616979381) (v₂ := 61350856630482) (s₂ := 2518143256166894971)
      (by decide) (by decide) (by decide) (by decide) abs_bound_4915249152_51200
      abs_bound_4915251200_53248

/-- Combine the checked bounds for grid indices 53248 through 54272. -/
private theorem abs_bound_4915253248_54272 :
    let p := refinedAbsBlock 53248 (refinedSplineSample 53248) 1024
    p.1 ≤ 28448780923853 ∧ p.2.1 ≤ 1167745819818744293 := by
  exact
    refined_abs_bounds_join (i := 53248) (m := 512) (j := 53760) (n := 512) (l := 1024) (v₁ :=
      14403104806449) (s₁ := 591166407635806489) (v₂ := 14045676117404) (s₂ := 576579412182937804)
      (by decide) (by decide) (by decide) (by decide) check53248 check53760

/-- Combine the checked bounds for grid indices 54272 through 55296. -/
private theorem abs_bound_4915254272_55296 :
    let p := refinedAbsBlock 54272 (refinedSplineSample 54272) 1024
    p.1 ≤ 27070127569992 ∧ p.2.1 ≤ 1110823317299050080 := by
  exact
    refined_abs_bounds_join (i := 54272) (m := 512) (j := 54784) (n := 512) (l := 1024) (v₁ :=
      13702196124799) (s₁ := 562351866785400053) (v₂ := 13367931445193) (s₂ := 548471450513650027)
      (by decide) (by decide) (by decide) (by decide) check54272 check54784

/-- Combine the checked bounds for grid indices 53248 through 55296. -/
private theorem abs_bound_4915253248_55296 :
    let p := refinedAbsBlock 53248 (refinedSplineSample 53248) 2048
    p.1 ≤ 55518908493845 ∧ p.2.1 ≤ 2278569137117794373 := by
  exact
    refined_abs_bounds_join (i := 53248) (m := 1024) (j := 54272) (n := 1024) (l := 2048) (v₁ :=
      28448780923853) (s₁ := 1167745819818744293) (v₂ := 27070127569992) (s₂ := 1110823317299050080)
      (by decide) (by decide) (by decide) (by decide) abs_bound_4915253248_54272
      abs_bound_4915254272_55296

/-- Combine the checked bounds for grid indices 55296 through 56320. -/
private theorem abs_bound_4915255296_56320 :
    let p := refinedAbsBlock 55296 (refinedSplineSample 55296) 1024
    p.1 ≤ 25755638617098 ∧ p.2.1 ≤ 1056654909570735556 := by
  exact
    refined_abs_bounds_join (i := 55296) (m := 512) (j := 55808) (n := 512) (l := 1024) (v₁ :=
      13039126250108) (s₁ := 534930757633806896) (v₂ := 12716512366990) (s₂ := 521724151936928660)
      (by decide) (by decide) (by decide) (by decide) check55296 check55808

/-- Combine the checked bounds for grid indices 56320 through 57344. -/
private theorem abs_bound_4915256320_57344 :
    let p := refinedAbsBlock 56320 (refinedSplineSample 56320) 1024
    p.1 ≤ 24498992354557 ∧ p.2.1 ≤ 1005126830878867035 := by
  exact
    refined_abs_bounds_join (i := 56320) (m := 512) (j := 56832) (n := 512) (l := 1024) (v₁ :=
      12402082942303) (s₁ := 508844396026767322) (v₂ := 12096909412254) (s₂ := 496282434852099713)
      (by decide) (by decide) (by decide) (by decide) check56320 check56832

/-- Combine the checked bounds for grid indices 55296 through 57344. -/
private theorem abs_bound_4915255296_57344 :
    let p := refinedAbsBlock 55296 (refinedSplineSample 55296) 2048
    p.1 ≤ 50254630971655 ∧ p.2.1 ≤ 2061781740449602591 := by
  exact
    refined_abs_bounds_join (i := 55296) (m := 1024) (j := 56320) (n := 1024) (l := 2048) (v₁ :=
      25755638617098) (s₁ := 1056654909570735556) (v₂ := 24498992354557) (s₂ := 1005126830878867035)
      (by decide) (by decide) (by decide) (by decide) abs_bound_4915255296_56320
      abs_bound_4915256320_57344

/-- Combine the checked bounds for grid indices 53248 through 57344. -/
private theorem abs_bound_4915253248_57344 :
    let p := refinedAbsBlock 53248 (refinedSplineSample 53248) 4096
    p.1 ≤ 105773539465500 ∧ p.2.1 ≤ 4340350877567396964 := by
  exact
    refined_abs_bounds_join (i := 53248) (m := 2048) (j := 55296) (n := 2048) (l := 4096) (v₁ :=
      55518908493845) (s₁ := 2278569137117794373) (v₂ := 50254630971655) (s₂ := 2061781740449602591)
      (by decide) (by decide) (by decide) (by decide) abs_bound_4915253248_55296
      abs_bound_4915255296_57344

/-- Combine the checked bounds for grid indices 49152 through 57344. -/
public theorem abs_bound_49152 :
    let p := refinedAbsBlock 49152 (refinedSplineSample 49152) 8192
    p.1 ≤ 234542970966383 ∧ p.2.1 ≤ 9640398682351271316 := by
  exact
    refined_abs_bounds_join (i := 49152) (m := 4096) (j := 53248) (n := 4096) (l := 8192) (v₁ :=
      128769431500883) (s₁ := 5300047804783874352) (v₂ := 105773539465500) (s₂ :=
      4340350877567396964) (by decide) (by decide) (by decide) (by decide)
      abs_bound_4915249152_53248 abs_bound_4915253248_57344

end PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert
