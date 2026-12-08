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

/-- Check the partition between grid indices 0 and 512. -/
private theorem check0 :
    let p := refinedAbsBlock 0 (refinedSplineSample 0) 512
    p.1 ≤ 16716959156 ∧ p.2.1 ≤ 3783927839929 := by
  exact
    refined_cubic_check_sound (i := 0) (parts :=
      [1, 63, 36, 1, 2, 4, 7, 14, 64, 64, 1, 63, 20, 10, 5, 3, 1, 1, 1, 23, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 512 and 1024. -/
private theorem check512 :
    let p := refinedAbsBlock 512 (refinedSplineSample 512) 512
    p.1 ≤ 3349746065 ∧ p.2.1 ≤ 2119275604064 := by
  exact
    refined_cubic_check_sound (i := 512) (parts :=
      [1, 37, 1, 2, 3, 7, 13, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64]) (by decide +kernel)

/-- Check the partition between grid indices 1024 and 1536. -/
private theorem check1024 :
    let p := refinedAbsBlock 1024 (refinedSplineSample 1024) 512
    p.1 ≤ 1949497823 ∧ p.2.1 ≤ 1655550092911 := by
  exact
    refined_cubic_check_sound (i := 1024) (parts :=
      [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 9, 1, 2, 3, 7, 14, 27, 64]) (by decide +kernel)

/-- Check the partition between grid indices 1536 and 2048. -/
private theorem check1536 :
    let p := refinedAbsBlock 1536 (refinedSplineSample 1536) 512
    p.1 ≤ 1871225023 ∧ p.2.1 ≤ 1173889330379 := by
  exact
    refined_cubic_check_sound (i := 1536) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 2048 and 2560. -/
private theorem check2048 :
    let p := refinedAbsBlock 2048 (refinedSplineSample 2048) 512
    p.1 ≤ 1308331526 ∧ p.2.1 ≤ 880160603820 := by
  exact
    refined_cubic_check_sound (i := 2048) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 2560 and 3072. -/
private theorem check2560 :
    let p := refinedAbsBlock 2560 (refinedSplineSample 2560) 512
    p.1 ≤ 673270803 ∧ p.2.1 ≤ 1383546222933 := by
  exact
    refined_cubic_check_sound (i := 2560) (parts :=
      [1, 63, 64, 1, 23, 12, 6, 3, 1, 1, 1, 16, 64, 1, 63, 64, 1, 63, 64]) (by decide +kernel)

/-- Check the partition between grid indices 3072 and 3584. -/
private theorem check3072 :
    let p := refinedAbsBlock 3072 (refinedSplineSample 3072) 512
    p.1 ≤ 1811031805 ∧ p.2.1 ≤ 601412773671 := by
  exact
    refined_cubic_check_sound (i := 3072) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 3584 and 4096. -/
private theorem check3584 :
    let p := refinedAbsBlock 3584 (refinedSplineSample 3584) 512
    p.1 ≤ 1401970701 ∧ p.2.1 ≤ 1966258841431 := by
  exact
    refined_cubic_check_sound (i := 3584) (parts :=
      [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 27, 13, 7, 3, 2, 1, 1, 10]) (by decide +kernel)

/-- Check the partition between grid indices 4096 and 4608. -/
private theorem check4096 :
    let p := refinedAbsBlock 4096 (refinedSplineSample 4096) 512
    p.1 ≤ 2322650310 ∧ p.2.1 ≤ 1722303819902 := by
  exact
    refined_cubic_check_sound (i := 4096) (parts :=
      [1, 6, 1, 2, 4, 7, 14, 29, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64]) (by decide +kernel)

/-- Check the partition between grid indices 4608 and 5120. -/
private theorem check4608 :
    let p := refinedAbsBlock 4608 (refinedSplineSample 4608) 512
    p.1 ≤ 3567512823 ∧ p.2.1 ≤ 2323187944069 := by
  exact
    refined_cubic_check_sound (i := 4608) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 5120 and 5632. -/
private theorem check5120 :
    let p := refinedAbsBlock 5120 (refinedSplineSample 5120) 512
    p.1 ≤ 1825696232 ∧ p.2.1 ≤ 3679593226396 := by
  exact
    refined_cubic_check_sound (i := 5120) (parts :=
      [1, 63, 64, 1, 15, 8, 4, 2, 1, 1, 32, 64, 1, 63, 64, 1, 63, 64]) (by decide +kernel)

/-- Check the partition between grid indices 5632 and 6144. -/
private theorem check5632 :
    let p := refinedAbsBlock 5632 (refinedSplineSample 5632) 512
    p.1 ≤ 4346535969 ∧ p.2.1 ≤ 1432373328516 := by
  exact
    refined_cubic_check_sound (i := 5632) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 6144 and 6656. -/
private theorem check6144 :
    let p := refinedAbsBlock 6144 (refinedSplineSample 6144) 512
    p.1 ≤ 1498858709 ∧ p.2.1 ≤ 2714989379323 := by
  exact
    refined_cubic_check_sound (i := 6144) (parts :=
      [1, 63, 64, 1, 63, 64, 1, 6, 1, 2, 4, 7, 14, 29, 64, 1, 63, 64]) (by decide +kernel)

/-- Check the partition between grid indices 6656 and 7168. -/
private theorem check6656 :
    let p := refinedAbsBlock 6656 (refinedSplineSample 6656) 512
    p.1 ≤ 4846327206 ∧ p.2.1 ≤ 1563443768886 := by
  exact
    refined_cubic_check_sound (i := 6656) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 7168 and 7680. -/
private theorem check7168 :
    let p := refinedAbsBlock 7168 (refinedSplineSample 7168) 512
    p.1 ≤ 6202069593 ∧ p.2.1 ≤ 6307958688950 := by
  exact
    refined_cubic_check_sound (i := 7168) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 7680 and 8192. -/
private theorem check7680 :
    let p := refinedAbsBlock 7680 (refinedSplineSample 7680) 512
    p.1 ≤ 3873950288 ∧ p.2.1 ≤ 10393740416390 := by
  exact
    refined_cubic_check_sound (i := 7680) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Combine the checked bounds for grid indices 0 through 1024. -/
private theorem abs_bound_00_1024 :
    let p := refinedAbsBlock 0 (refinedSplineSample 0) 1024
    p.1 ≤ 20066705221 ∧ p.2.1 ≤ 5903203443993 := by
  exact
    refined_abs_bounds_join (i := 0) (m := 512) (j := 512) (n := 512) (l := 1024) (v₁ :=
      16716959156) (s₁ := 3783927839929) (v₂ := 3349746065) (s₂ := 2119275604064) (by decide)
      (by decide) (by decide) (by decide) check0 check512

/-- Combine the checked bounds for grid indices 1024 through 2048. -/
private theorem abs_bound_01024_2048 :
    let p := refinedAbsBlock 1024 (refinedSplineSample 1024) 1024
    p.1 ≤ 3820722846 ∧ p.2.1 ≤ 2829439423290 := by
  exact
    refined_abs_bounds_join (i := 1024) (m := 512) (j := 1536) (n := 512) (l := 1024) (v₁ :=
      1949497823) (s₁ := 1655550092911) (v₂ := 1871225023) (s₂ := 1173889330379) (by decide)
      (by decide) (by decide) (by decide) check1024 check1536

/-- Combine the checked bounds for grid indices 0 through 2048. -/
private theorem abs_bound_00_2048 :
    let p := refinedAbsBlock 0 (refinedSplineSample 0) 2048
    p.1 ≤ 23887428067 ∧ p.2.1 ≤ 8732642867283 := by
  exact
    refined_abs_bounds_join (i := 0) (m := 1024) (j := 1024) (n := 1024) (l := 2048) (v₁ :=
      20066705221) (s₁ := 5903203443993) (v₂ := 3820722846) (s₂ := 2829439423290) (by decide)
      (by decide) (by decide) (by decide) abs_bound_00_1024 abs_bound_01024_2048

/-- Combine the checked bounds for grid indices 2048 through 3072. -/
private theorem abs_bound_02048_3072 :
    let p := refinedAbsBlock 2048 (refinedSplineSample 2048) 1024
    p.1 ≤ 1981602329 ∧ p.2.1 ≤ 2263706826753 := by
  exact
    refined_abs_bounds_join (i := 2048) (m := 512) (j := 2560) (n := 512) (l := 1024) (v₁ :=
      1308331526) (s₁ := 880160603820) (v₂ := 673270803) (s₂ := 1383546222933) (by decide)
      (by decide) (by decide) (by decide) check2048 check2560

/-- Combine the checked bounds for grid indices 3072 through 4096. -/
private theorem abs_bound_03072_4096 :
    let p := refinedAbsBlock 3072 (refinedSplineSample 3072) 1024
    p.1 ≤ 3213002506 ∧ p.2.1 ≤ 2567671615102 := by
  exact
    refined_abs_bounds_join (i := 3072) (m := 512) (j := 3584) (n := 512) (l := 1024) (v₁ :=
      1811031805) (s₁ := 601412773671) (v₂ := 1401970701) (s₂ := 1966258841431) (by decide)
      (by decide) (by decide) (by decide) check3072 check3584

/-- Combine the checked bounds for grid indices 2048 through 4096. -/
private theorem abs_bound_02048_4096 :
    let p := refinedAbsBlock 2048 (refinedSplineSample 2048) 2048
    p.1 ≤ 5194604835 ∧ p.2.1 ≤ 4831378441855 := by
  exact
    refined_abs_bounds_join (i := 2048) (m := 1024) (j := 3072) (n := 1024) (l := 2048) (v₁ :=
      1981602329) (s₁ := 2263706826753) (v₂ := 3213002506) (s₂ := 2567671615102) (by decide)
      (by decide) (by decide) (by decide) abs_bound_02048_3072 abs_bound_03072_4096

/-- Combine the checked bounds for grid indices 0 through 4096. -/
private theorem abs_bound_00_4096 :
    let p := refinedAbsBlock 0 (refinedSplineSample 0) 4096
    p.1 ≤ 29082032902 ∧ p.2.1 ≤ 13564021309138 := by
  exact
    refined_abs_bounds_join (i := 0) (m := 2048) (j := 2048) (n := 2048) (l := 4096) (v₁ :=
      23887428067) (s₁ := 8732642867283) (v₂ := 5194604835) (s₂ := 4831378441855) (by decide)
      (by decide) (by decide) (by decide) abs_bound_00_2048 abs_bound_02048_4096

/-- Combine the checked bounds for grid indices 4096 through 5120. -/
private theorem abs_bound_04096_5120 :
    let p := refinedAbsBlock 4096 (refinedSplineSample 4096) 1024
    p.1 ≤ 5890163133 ∧ p.2.1 ≤ 4045491763971 := by
  exact
    refined_abs_bounds_join (i := 4096) (m := 512) (j := 4608) (n := 512) (l := 1024) (v₁ :=
      2322650310) (s₁ := 1722303819902) (v₂ := 3567512823) (s₂ := 2323187944069) (by decide)
      (by decide) (by decide) (by decide) check4096 check4608

/-- Combine the checked bounds for grid indices 5120 through 6144. -/
private theorem abs_bound_05120_6144 :
    let p := refinedAbsBlock 5120 (refinedSplineSample 5120) 1024
    p.1 ≤ 6172232201 ∧ p.2.1 ≤ 5111966554912 := by
  exact
    refined_abs_bounds_join (i := 5120) (m := 512) (j := 5632) (n := 512) (l := 1024) (v₁ :=
      1825696232) (s₁ := 3679593226396) (v₂ := 4346535969) (s₂ := 1432373328516) (by decide)
      (by decide) (by decide) (by decide) check5120 check5632

/-- Combine the checked bounds for grid indices 4096 through 6144. -/
private theorem abs_bound_04096_6144 :
    let p := refinedAbsBlock 4096 (refinedSplineSample 4096) 2048
    p.1 ≤ 12062395334 ∧ p.2.1 ≤ 9157458318883 := by
  exact
    refined_abs_bounds_join (i := 4096) (m := 1024) (j := 5120) (n := 1024) (l := 2048) (v₁ :=
      5890163133) (s₁ := 4045491763971) (v₂ := 6172232201) (s₂ := 5111966554912) (by decide)
      (by decide) (by decide) (by decide) abs_bound_04096_5120 abs_bound_05120_6144

/-- Combine the checked bounds for grid indices 6144 through 7168. -/
private theorem abs_bound_06144_7168 :
    let p := refinedAbsBlock 6144 (refinedSplineSample 6144) 1024
    p.1 ≤ 6345185915 ∧ p.2.1 ≤ 4278433148209 := by
  exact
    refined_abs_bounds_join (i := 6144) (m := 512) (j := 6656) (n := 512) (l := 1024) (v₁ :=
      1498858709) (s₁ := 2714989379323) (v₂ := 4846327206) (s₂ := 1563443768886) (by decide)
      (by decide) (by decide) (by decide) check6144 check6656

/-- Combine the checked bounds for grid indices 7168 through 8192. -/
private theorem abs_bound_07168_8192 :
    let p := refinedAbsBlock 7168 (refinedSplineSample 7168) 1024
    p.1 ≤ 10076019881 ∧ p.2.1 ≤ 16701699105340 := by
  exact
    refined_abs_bounds_join (i := 7168) (m := 512) (j := 7680) (n := 512) (l := 1024) (v₁ :=
      6202069593) (s₁ := 6307958688950) (v₂ := 3873950288) (s₂ := 10393740416390) (by decide)
      (by decide) (by decide) (by decide) check7168 check7680

/-- Combine the checked bounds for grid indices 6144 through 8192. -/
private theorem abs_bound_06144_8192 :
    let p := refinedAbsBlock 6144 (refinedSplineSample 6144) 2048
    p.1 ≤ 16421205796 ∧ p.2.1 ≤ 20980132253549 := by
  exact
    refined_abs_bounds_join (i := 6144) (m := 1024) (j := 7168) (n := 1024) (l := 2048) (v₁ :=
      6345185915) (s₁ := 4278433148209) (v₂ := 10076019881) (s₂ := 16701699105340) (by decide)
      (by decide) (by decide) (by decide) abs_bound_06144_7168 abs_bound_07168_8192

/-- Combine the checked bounds for grid indices 4096 through 8192. -/
private theorem abs_bound_04096_8192 :
    let p := refinedAbsBlock 4096 (refinedSplineSample 4096) 4096
    p.1 ≤ 28483601130 ∧ p.2.1 ≤ 30137590572432 := by
  exact
    refined_abs_bounds_join (i := 4096) (m := 2048) (j := 6144) (n := 2048) (l := 4096) (v₁ :=
      12062395334) (s₁ := 9157458318883) (v₂ := 16421205796) (s₂ := 20980132253549) (by decide)
      (by decide) (by decide) (by decide) abs_bound_04096_6144 abs_bound_06144_8192

/-- Combine the checked bounds for grid indices 0 through 8192. -/
public theorem abs_bound_0 :
    let p := refinedAbsBlock 0 (refinedSplineSample 0) 8192
    p.1 ≤ 57565634032 ∧ p.2.1 ≤ 43701611881570 := by
  exact
    refined_abs_bounds_join (i := 0) (m := 4096) (j := 4096) (n := 4096) (l := 8192) (v₁ :=
      29082032902) (s₁ := 13564021309138) (v₂ := 28483601130) (s₂ := 30137590572432) (by decide)
      (by decide) (by decide) (by decide) abs_bound_00_4096 abs_bound_04096_8192

end PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert
