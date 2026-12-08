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

/-- Check the partition between grid indices 8192 and 8704. -/
private theorem check8192 :
    let p := refinedAbsBlock 8192 (refinedSplineSample 8192) 512
    p.1 ≤ 11325585118 ∧ p.2.1 ≤ 4015374607458 := by
  exact
    refined_cubic_check_sound (i := 8192) (parts :=
      [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 4, 2, 1, 1, 55, 64]) (by decide +kernel)

/-- Check the partition between grid indices 8704 and 9216. -/
private theorem check8704 :
    let p := refinedAbsBlock 8704 (refinedSplineSample 8704) 512
    p.1 ≤ 9031580681 ∧ p.2.1 ≤ 3001845165679 := by
  exact
    refined_cubic_check_sound (i := 8704) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 9216 and 9728. -/
private theorem check9216 :
    let p := refinedAbsBlock 9216 (refinedSplineSample 9216) 512
    p.1 ≤ 25678693230 ∧ p.2.1 ≤ 16838847619824 := by
  exact
    refined_cubic_check_sound (i := 9216) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 9728 and 10240. -/
private theorem check9728 :
    let p := refinedAbsBlock 9728 (refinedSplineSample 9728) 512
    p.1 ≤ 10925420570 ∧ p.2.1 ≤ 36073993115460 := by
  exact
    refined_cubic_check_sound (i := 9728) (parts :=
      [1, 63, 64, 1, 63, 64, 1, 63, 29, 15, 7, 4, 2, 1, 1, 5, 1, 63, 64]) (by decide +kernel)

/-- Check the partition between grid indices 10240 and 10752. -/
private theorem check10240 :
    let p := refinedAbsBlock 10240 (refinedSplineSample 10240) 512
    p.1 ≤ 19306123875 ∧ p.2.1 ≤ 28726459715403 := by
  exact
    refined_cubic_check_sound (i := 10240) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 10752 and 11264. -/
private theorem check10752 :
    let p := refinedAbsBlock 10752 (refinedSplineSample 10752) 512
    p.1 ≤ 11586526642 ∧ p.2.1 ≤ 12684519588071 := by
  exact
    refined_cubic_check_sound (i := 10752) (parts :=
      [1, 63, 64, 1, 63, 64, 1, 23, 11, 6, 3, 1, 1, 1, 17, 64, 1, 63, 64]) (by decide +kernel)

/-- Check the partition between grid indices 11264 and 11776. -/
private theorem check11264 :
    let p := refinedAbsBlock 11264 (refinedSplineSample 11264) 512
    p.1 ≤ 56440554619 ∧ p.2.1 ≤ 41753904789371 := by
  exact
    refined_cubic_check_sound (i := 11264) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 11776 and 12288. -/
private theorem check11776 :
    let p := refinedAbsBlock 11776 (refinedSplineSample 11776) 512
    p.1 ≤ 88922191006 ∧ p.2.1 ≤ 124295962546015 := by
  exact
    refined_cubic_check_sound (i := 11776) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 12288 and 12800. -/
private theorem check12288 :
    let p := refinedAbsBlock 12288 (refinedSplineSample 12288) 512
    p.1 ≤ 35983421836 ∧ p.2.1 ≤ 189070505618303 := by
  exact
    refined_cubic_check_sound (i := 12288) (parts :=
      [1, 63, 64, 1, 63, 64, 1, 63, 62, 1, 1, 1, 63, 64]) (by decide +kernel)

/-- Check the partition between grid indices 12800 and 13312. -/
private theorem check12800 :
    let p := refinedAbsBlock 12800 (refinedSplineSample 12800) 512
    p.1 ≤ 109006648726 ∧ p.2.1 ≤ 154314972343440 := by
  exact
    refined_cubic_check_sound (i := 12800) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 13312 and 13824. -/
private theorem check13312 :
    let p := refinedAbsBlock 13312 (refinedSplineSample 13312) 512
    p.1 ≤ 185397306252 ∧ p.2.1 ≤ 61733328490739 := by
  exact
    refined_cubic_check_sound (i := 13312) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 13824 and 14336. -/
private theorem check13824 :
    let p := refinedAbsBlock 13824 (refinedSplineSample 13824) 512
    p.1 ≤ 84382058912 ∧ p.2.1 ≤ 151280651873047 := by
  exact
    refined_cubic_check_sound (i := 13824) (parts :=
      [1, 63, 64, 1, 63, 64, 1, 21, 10, 5, 3, 1, 1, 1, 21, 64, 1, 63, 64]) (by decide +kernel)

/-- Check the partition between grid indices 14336 and 14848. -/
private theorem check14336 :
    let p := refinedAbsBlock 14336 (refinedSplineSample 14336) 512
    p.1 ≤ 425107406438 ∧ p.2.1 ≤ 135433244034626 := by
  exact
    refined_cubic_check_sound (i := 14336) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 14848 and 15360. -/
private theorem check14848 :
    let p := refinedAbsBlock 14848 (refinedSplineSample 14848) 512
    p.1 ≤ 895358588265 ∧ p.2.1 ≤ 792782867994744 := by
  exact
    refined_cubic_check_sound (i := 14848) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 15360 and 15872. -/
private theorem check15360 :
    let p := refinedAbsBlock 15360 (refinedSplineSample 15360) 512
    p.1 ≤ 1011877431900 ∧ p.2.1 ≤ 1822191669284770 := by
  exact
    refined_cubic_check_sound (i := 15360) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 15872 and 16384. -/
private theorem check15872 :
    let p := refinedAbsBlock 15872 (refinedSplineSample 15872) 512
    p.1 ≤ 474060920579 ∧ p.2.1 ≤ 2609375033535810 := by
  exact
    refined_cubic_check_sound (i := 15872) (parts :=
      [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 25, 12, 6, 3, 2, 1, 1, 14]) (by decide +kernel)

/-- Combine the checked bounds for grid indices 8192 through 9216. -/
private theorem abs_bound_81928192_9216 :
    let p := refinedAbsBlock 8192 (refinedSplineSample 8192) 1024
    p.1 ≤ 20357165799 ∧ p.2.1 ≤ 7017219773137 := by
  exact
    refined_abs_bounds_join (i := 8192) (m := 512) (j := 8704) (n := 512) (l := 1024) (v₁ :=
      11325585118) (s₁ := 4015374607458) (v₂ := 9031580681) (s₂ := 3001845165679) (by decide)
      (by decide) (by decide) (by decide) check8192 check8704

/-- Combine the checked bounds for grid indices 9216 through 10240. -/
private theorem abs_bound_81929216_10240 :
    let p := refinedAbsBlock 9216 (refinedSplineSample 9216) 1024
    p.1 ≤ 36604113800 ∧ p.2.1 ≤ 52912840735284 := by
  exact
    refined_abs_bounds_join (i := 9216) (m := 512) (j := 9728) (n := 512) (l := 1024) (v₁ :=
      25678693230) (s₁ := 16838847619824) (v₂ := 10925420570) (s₂ := 36073993115460) (by decide)
      (by decide) (by decide) (by decide) check9216 check9728

/-- Combine the checked bounds for grid indices 8192 through 10240. -/
private theorem abs_bound_81928192_10240 :
    let p := refinedAbsBlock 8192 (refinedSplineSample 8192) 2048
    p.1 ≤ 56961279599 ∧ p.2.1 ≤ 59930060508421 := by
  exact
    refined_abs_bounds_join (i := 8192) (m := 1024) (j := 9216) (n := 1024) (l := 2048) (v₁ :=
      20357165799) (s₁ := 7017219773137) (v₂ := 36604113800) (s₂ := 52912840735284) (by decide)
      (by decide) (by decide) (by decide) abs_bound_81928192_9216 abs_bound_81929216_10240

/-- Combine the checked bounds for grid indices 10240 through 11264. -/
private theorem abs_bound_819210240_11264 :
    let p := refinedAbsBlock 10240 (refinedSplineSample 10240) 1024
    p.1 ≤ 30892650517 ∧ p.2.1 ≤ 41410979303474 := by
  exact
    refined_abs_bounds_join (i := 10240) (m := 512) (j := 10752) (n := 512) (l := 1024) (v₁ :=
      19306123875) (s₁ := 28726459715403) (v₂ := 11586526642) (s₂ := 12684519588071) (by decide)
      (by decide) (by decide) (by decide) check10240 check10752

/-- Combine the checked bounds for grid indices 11264 through 12288. -/
private theorem abs_bound_819211264_12288 :
    let p := refinedAbsBlock 11264 (refinedSplineSample 11264) 1024
    p.1 ≤ 145362745625 ∧ p.2.1 ≤ 166049867335386 := by
  exact
    refined_abs_bounds_join (i := 11264) (m := 512) (j := 11776) (n := 512) (l := 1024) (v₁ :=
      56440554619) (s₁ := 41753904789371) (v₂ := 88922191006) (s₂ := 124295962546015) (by decide)
      (by decide) (by decide) (by decide) check11264 check11776

/-- Combine the checked bounds for grid indices 10240 through 12288. -/
private theorem abs_bound_819210240_12288 :
    let p := refinedAbsBlock 10240 (refinedSplineSample 10240) 2048
    p.1 ≤ 176255396142 ∧ p.2.1 ≤ 207460846638860 := by
  exact
    refined_abs_bounds_join (i := 10240) (m := 1024) (j := 11264) (n := 1024) (l := 2048) (v₁ :=
      30892650517) (s₁ := 41410979303474) (v₂ := 145362745625) (s₂ := 166049867335386) (by decide)
      (by decide) (by decide) (by decide) abs_bound_819210240_11264 abs_bound_819211264_12288

/-- Combine the checked bounds for grid indices 8192 through 12288. -/
private theorem abs_bound_81928192_12288 :
    let p := refinedAbsBlock 8192 (refinedSplineSample 8192) 4096
    p.1 ≤ 233216675741 ∧ p.2.1 ≤ 267390907147281 := by
  exact
    refined_abs_bounds_join (i := 8192) (m := 2048) (j := 10240) (n := 2048) (l := 4096) (v₁ :=
      56961279599) (s₁ := 59930060508421) (v₂ := 176255396142) (s₂ := 207460846638860) (by decide)
      (by decide) (by decide) (by decide) abs_bound_81928192_10240 abs_bound_819210240_12288

/-- Combine the checked bounds for grid indices 12288 through 13312. -/
private theorem abs_bound_819212288_13312 :
    let p := refinedAbsBlock 12288 (refinedSplineSample 12288) 1024
    p.1 ≤ 144990070562 ∧ p.2.1 ≤ 343385477961743 := by
  exact
    refined_abs_bounds_join (i := 12288) (m := 512) (j := 12800) (n := 512) (l := 1024) (v₁ :=
      35983421836) (s₁ := 189070505618303) (v₂ := 109006648726) (s₂ := 154314972343440) (by decide)
      (by decide) (by decide) (by decide) check12288 check12800

/-- Combine the checked bounds for grid indices 13312 through 14336. -/
private theorem abs_bound_819213312_14336 :
    let p := refinedAbsBlock 13312 (refinedSplineSample 13312) 1024
    p.1 ≤ 269779365164 ∧ p.2.1 ≤ 213013980363786 := by
  exact
    refined_abs_bounds_join (i := 13312) (m := 512) (j := 13824) (n := 512) (l := 1024) (v₁ :=
      185397306252) (s₁ := 61733328490739) (v₂ := 84382058912) (s₂ := 151280651873047) (by decide)
      (by decide) (by decide) (by decide) check13312 check13824

/-- Combine the checked bounds for grid indices 12288 through 14336. -/
private theorem abs_bound_819212288_14336 :
    let p := refinedAbsBlock 12288 (refinedSplineSample 12288) 2048
    p.1 ≤ 414769435726 ∧ p.2.1 ≤ 556399458325529 := by
  exact
    refined_abs_bounds_join (i := 12288) (m := 1024) (j := 13312) (n := 1024) (l := 2048) (v₁ :=
      144990070562) (s₁ := 343385477961743) (v₂ := 269779365164) (s₂ := 213013980363786) (by decide)
      (by decide) (by decide) (by decide) abs_bound_819212288_13312 abs_bound_819213312_14336

/-- Combine the checked bounds for grid indices 14336 through 15360. -/
private theorem abs_bound_819214336_15360 :
    let p := refinedAbsBlock 14336 (refinedSplineSample 14336) 1024
    p.1 ≤ 1320465994703 ∧ p.2.1 ≤ 928216112029370 := by
  exact
    refined_abs_bounds_join (i := 14336) (m := 512) (j := 14848) (n := 512) (l := 1024) (v₁ :=
      425107406438) (s₁ := 135433244034626) (v₂ := 895358588265) (s₂ := 792782867994744) (by decide)
      (by decide) (by decide) (by decide) check14336 check14848

/-- Combine the checked bounds for grid indices 15360 through 16384. -/
private theorem abs_bound_819215360_16384 :
    let p := refinedAbsBlock 15360 (refinedSplineSample 15360) 1024
    p.1 ≤ 1485938352479 ∧ p.2.1 ≤ 4431566702820580 := by
  exact
    refined_abs_bounds_join (i := 15360) (m := 512) (j := 15872) (n := 512) (l := 1024) (v₁ :=
      1011877431900) (s₁ := 1822191669284770) (v₂ := 474060920579) (s₂ := 2609375033535810)
      (by decide) (by decide) (by decide) (by decide) check15360 check15872

/-- Combine the checked bounds for grid indices 14336 through 16384. -/
private theorem abs_bound_819214336_16384 :
    let p := refinedAbsBlock 14336 (refinedSplineSample 14336) 2048
    p.1 ≤ 2806404347182 ∧ p.2.1 ≤ 5359782814849950 := by
  exact
    refined_abs_bounds_join (i := 14336) (m := 1024) (j := 15360) (n := 1024) (l := 2048) (v₁ :=
      1320465994703) (s₁ := 928216112029370) (v₂ := 1485938352479) (s₂ := 4431566702820580)
      (by decide) (by decide) (by decide) (by decide) abs_bound_819214336_15360
      abs_bound_819215360_16384

/-- Combine the checked bounds for grid indices 12288 through 16384. -/
private theorem abs_bound_819212288_16384 :
    let p := refinedAbsBlock 12288 (refinedSplineSample 12288) 4096
    p.1 ≤ 3221173782908 ∧ p.2.1 ≤ 5916182273175479 := by
  exact
    refined_abs_bounds_join (i := 12288) (m := 2048) (j := 14336) (n := 2048) (l := 4096) (v₁ :=
      414769435726) (s₁ := 556399458325529) (v₂ := 2806404347182) (s₂ := 5359782814849950)
      (by decide) (by decide) (by decide) (by decide) abs_bound_819212288_14336
      abs_bound_819214336_16384

/-- Combine the checked bounds for grid indices 8192 through 16384. -/
public theorem abs_bound_8192 :
    let p := refinedAbsBlock 8192 (refinedSplineSample 8192) 8192
    p.1 ≤ 3454390458649 ∧ p.2.1 ≤ 6183573180322760 := by
  exact
    refined_abs_bounds_join (i := 8192) (m := 4096) (j := 12288) (n := 4096) (l := 8192) (v₁ :=
      233216675741) (s₁ := 267390907147281) (v₂ := 3221173782908) (s₂ := 5916182273175479)
      (by decide) (by decide) (by decide) (by decide) abs_bound_81928192_12288
      abs_bound_819212288_16384

end PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert
