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

/-- Check the partition between grid indices 32768 and 33280. -/
private theorem check32768 :
    let p := refinedAbsBlock 32768 (refinedSplineSample 32768) 512
    p.1 ≤ 24081277784115 ∧ p.2.1 ≤ 870395396041207013 := by
  exact
    refined_cubic_check_sound (i := 32768) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 33280 and 33792. -/
private theorem check33280 :
    let p := refinedAbsBlock 33280 (refinedSplineSample 33280) 512
    p.1 ≤ 22300745316687 ∧ p.2.1 ≤ 894035776340804304 := by
  exact
    refined_cubic_check_sound (i := 33280) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 33792 and 34304. -/
private theorem check33792 :
    let p := refinedAbsBlock 33792 (refinedSplineSample 33792) 512
    p.1 ≤ 20467648441218 ∧ p.2.1 ≤ 915821655142638109 := by
  exact
    refined_cubic_check_sound (i := 33792) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 34304 and 34816. -/
private theorem check34304 :
    let p := refinedAbsBlock 34304 (refinedSplineSample 34304) 512
    p.1 ≤ 18592540159972 ∧ p.2.1 ≤ 935705452992364156 := by
  exact
    refined_cubic_check_sound (i := 34304) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 34816 and 35328. -/
private theorem check34816 :
    let p := refinedAbsBlock 34816 (refinedSplineSample 34816) 512
    p.1 ≤ 16683204275252 ∧ p.2.1 ≤ 953649036825447749 := by
  exact
    refined_cubic_check_sound (i := 34816) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 35328 and 35840. -/
private theorem check35328 :
    let p := refinedAbsBlock 35328 (refinedSplineSample 35328) 512
    p.1 ≤ 14739648280015 ∧ p.2.1 ≤ 969618175450164233 := by
  exact
    refined_cubic_check_sound (i := 35328) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 35840 and 36352. -/
private theorem check35840 :
    let p := refinedAbsBlock 35840 (refinedSplineSample 35840) 512
    p.1 ≤ 12759804058990 ∧ p.2.1 ≤ 983575722285960233 := by
  exact
    refined_cubic_check_sound (i := 35840) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 36352 and 36864. -/
private theorem check36352 :
    let p := refinedAbsBlock 36352 (refinedSplineSample 36352) 512
    p.1 ≤ 10753072172698 ∧ p.2.1 ≤ 995489711447241808 := by
  exact
    refined_cubic_check_sound (i := 36352) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 36864 and 37376. -/
private theorem check36864 :
    let p := refinedAbsBlock 36864 (refinedSplineSample 36864) 512
    p.1 ≤ 8731781228634 ∧ p.2.1 ≤ 1005339670086270943 := by
  exact
    refined_cubic_check_sound (i := 36864) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 37376 and 37888. -/
private theorem check37376 :
    let p := refinedAbsBlock 37376 (refinedSplineSample 37376) 512
    p.1 ≤ 6698312112647 ∧ p.2.1 ≤ 1013112620221521504 := by
  exact
    refined_cubic_check_sound (i := 37376) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 37888 and 38400. -/
private theorem check37888 :
    let p := refinedAbsBlock 37888 (refinedSplineSample 37888) 512
    p.1 ≤ 4656307369779 ∧ p.2.1 ≤ 1018798165811893380 := by
  exact
    refined_cubic_check_sound (i := 37888) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 38400 and 38912. -/
private theorem check38400 :
    let p := refinedAbsBlock 38400 (refinedSplineSample 38400) 512
    p.1 ≤ 2605468158689 ∧ p.2.1 ≤ 1022387860480885897 := by
  exact
    refined_cubic_check_sound (i := 38400) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 38912 and 39424. -/
private theorem check38912 :
    let p := refinedAbsBlock 38912 (refinedSplineSample 38912) 512
    p.1 ≤ 659872386610 ∧ p.2.1 ≤ 1023877901488086166 := by
  exact
    refined_cubic_check_sound (i := 38912) (parts :=
      [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 2, 1, 1, 1, 58, 64]) (by decide +kernel)

/-- Check the partition between grid indices 39424 and 39936. -/
private theorem check39424 :
    let p := refinedAbsBlock 39424 (refinedSplineSample 39424) 512
    p.1 ≤ 1542629761073 ∧ p.2.1 ≤ 1023423163293172563 := by
  exact
    refined_cubic_check_sound (i := 39424) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 39936 and 40448. -/
private theorem check39936 :
    let p := refinedAbsBlock 39936 (refinedSplineSample 39936) 512
    p.1 ≤ 3653712272732 ∧ p.2.1 ≤ 1020898163554349104 := by
  exact
    refined_cubic_check_sound (i := 39936) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 40448 and 40960. -/
private theorem check40448 :
    let p := refinedAbsBlock 40448 (refinedSplineSample 40448) 512
    p.1 ≤ 5794208416981 ∧ p.2.1 ≤ 1016197963103690711 := by
  exact
    refined_cubic_check_sound (i := 40448) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Combine the checked bounds for grid indices 32768 through 33792. -/
private theorem abs_bound_3276832768_33792 :
    let p := refinedAbsBlock 32768 (refinedSplineSample 32768) 1024
    p.1 ≤ 46382023100802 ∧ p.2.1 ≤ 1764431172382011317 := by
  exact
    refined_abs_bounds_join (i := 32768) (m := 512) (j := 33280) (n := 512) (l := 1024) (v₁ :=
      24081277784115) (s₁ := 870395396041207013) (v₂ := 22300745316687) (s₂ := 894035776340804304)
      (by decide) (by decide) (by decide) (by decide) check32768 check33280

/-- Combine the checked bounds for grid indices 33792 through 34816. -/
private theorem abs_bound_3276833792_34816 :
    let p := refinedAbsBlock 33792 (refinedSplineSample 33792) 1024
    p.1 ≤ 39060188601190 ∧ p.2.1 ≤ 1851527108135002265 := by
  exact
    refined_abs_bounds_join (i := 33792) (m := 512) (j := 34304) (n := 512) (l := 1024) (v₁ :=
      20467648441218) (s₁ := 915821655142638109) (v₂ := 18592540159972) (s₂ := 935705452992364156)
      (by decide) (by decide) (by decide) (by decide) check33792 check34304

/-- Combine the checked bounds for grid indices 32768 through 34816. -/
private theorem abs_bound_3276832768_34816 :
    let p := refinedAbsBlock 32768 (refinedSplineSample 32768) 2048
    p.1 ≤ 85442211701992 ∧ p.2.1 ≤ 3615958280517013582 := by
  exact
    refined_abs_bounds_join (i := 32768) (m := 1024) (j := 33792) (n := 1024) (l := 2048) (v₁ :=
      46382023100802) (s₁ := 1764431172382011317) (v₂ := 39060188601190) (s₂ := 1851527108135002265)
      (by decide) (by decide) (by decide) (by decide) abs_bound_3276832768_33792
      abs_bound_3276833792_34816

/-- Combine the checked bounds for grid indices 34816 through 35840. -/
private theorem abs_bound_3276834816_35840 :
    let p := refinedAbsBlock 34816 (refinedSplineSample 34816) 1024
    p.1 ≤ 31422852555267 ∧ p.2.1 ≤ 1923267212275611982 := by
  exact
    refined_abs_bounds_join (i := 34816) (m := 512) (j := 35328) (n := 512) (l := 1024) (v₁ :=
      16683204275252) (s₁ := 953649036825447749) (v₂ := 14739648280015) (s₂ := 969618175450164233)
      (by decide) (by decide) (by decide) (by decide) check34816 check35328

/-- Combine the checked bounds for grid indices 35840 through 36864. -/
private theorem abs_bound_3276835840_36864 :
    let p := refinedAbsBlock 35840 (refinedSplineSample 35840) 1024
    p.1 ≤ 23512876231688 ∧ p.2.1 ≤ 1979065433733202041 := by
  exact
    refined_abs_bounds_join (i := 35840) (m := 512) (j := 36352) (n := 512) (l := 1024) (v₁ :=
      12759804058990) (s₁ := 983575722285960233) (v₂ := 10753072172698) (s₂ := 995489711447241808)
      (by decide) (by decide) (by decide) (by decide) check35840 check36352

/-- Combine the checked bounds for grid indices 34816 through 36864. -/
private theorem abs_bound_3276834816_36864 :
    let p := refinedAbsBlock 34816 (refinedSplineSample 34816) 2048
    p.1 ≤ 54935728786955 ∧ p.2.1 ≤ 3902332646008814023 := by
  exact
    refined_abs_bounds_join (i := 34816) (m := 1024) (j := 35840) (n := 1024) (l := 2048) (v₁ :=
      31422852555267) (s₁ := 1923267212275611982) (v₂ := 23512876231688) (s₂ := 1979065433733202041)
      (by decide) (by decide) (by decide) (by decide) abs_bound_3276834816_35840
      abs_bound_3276835840_36864

/-- Combine the checked bounds for grid indices 32768 through 36864. -/
private theorem abs_bound_3276832768_36864 :
    let p := refinedAbsBlock 32768 (refinedSplineSample 32768) 4096
    p.1 ≤ 140377940488947 ∧ p.2.1 ≤ 7518290926525827605 := by
  exact
    refined_abs_bounds_join (i := 32768) (m := 2048) (j := 34816) (n := 2048) (l := 4096) (v₁ :=
      85442211701992) (s₁ := 3615958280517013582) (v₂ := 54935728786955) (s₂ := 3902332646008814023)
      (by decide) (by decide) (by decide) (by decide) abs_bound_3276832768_34816
      abs_bound_3276834816_36864

/-- Combine the checked bounds for grid indices 36864 through 37888. -/
private theorem abs_bound_3276836864_37888 :
    let p := refinedAbsBlock 36864 (refinedSplineSample 36864) 1024
    p.1 ≤ 15430093341281 ∧ p.2.1 ≤ 2018452290307792447 := by
  exact
    refined_abs_bounds_join (i := 36864) (m := 512) (j := 37376) (n := 512) (l := 1024) (v₁ :=
      8731781228634) (s₁ := 1005339670086270943) (v₂ := 6698312112647) (s₂ := 1013112620221521504)
      (by decide) (by decide) (by decide) (by decide) check36864 check37376

/-- Combine the checked bounds for grid indices 37888 through 38912. -/
private theorem abs_bound_3276837888_38912 :
    let p := refinedAbsBlock 37888 (refinedSplineSample 37888) 1024
    p.1 ≤ 7261775528468 ∧ p.2.1 ≤ 2041186026292779277 := by
  exact
    refined_abs_bounds_join (i := 37888) (m := 512) (j := 38400) (n := 512) (l := 1024) (v₁ :=
      4656307369779) (s₁ := 1018798165811893380) (v₂ := 2605468158689) (s₂ := 1022387860480885897)
      (by decide) (by decide) (by decide) (by decide) check37888 check38400

/-- Combine the checked bounds for grid indices 36864 through 38912. -/
private theorem abs_bound_3276836864_38912 :
    let p := refinedAbsBlock 36864 (refinedSplineSample 36864) 2048
    p.1 ≤ 22691868869749 ∧ p.2.1 ≤ 4059638316600571724 := by
  exact
    refined_abs_bounds_join (i := 36864) (m := 1024) (j := 37888) (n := 1024) (l := 2048) (v₁ :=
      15430093341281) (s₁ := 2018452290307792447) (v₂ := 7261775528468) (s₂ := 2041186026292779277)
      (by decide) (by decide) (by decide) (by decide) abs_bound_3276836864_37888
      abs_bound_3276837888_38912

/-- Combine the checked bounds for grid indices 38912 through 39936. -/
private theorem abs_bound_3276838912_39936 :
    let p := refinedAbsBlock 38912 (refinedSplineSample 38912) 1024
    p.1 ≤ 2202502147683 ∧ p.2.1 ≤ 2047301064781258729 := by
  exact
    refined_abs_bounds_join (i := 38912) (m := 512) (j := 39424) (n := 512) (l := 1024) (v₁ :=
      659872386610) (s₁ := 1023877901488086166) (v₂ := 1542629761073) (s₂ := 1023423163293172563)
      (by decide) (by decide) (by decide) (by decide) check38912 check39424

/-- Combine the checked bounds for grid indices 39936 through 40960. -/
private theorem abs_bound_3276839936_40960 :
    let p := refinedAbsBlock 39936 (refinedSplineSample 39936) 1024
    p.1 ≤ 9447920689713 ∧ p.2.1 ≤ 2037096126658039815 := by
  exact
    refined_abs_bounds_join (i := 39936) (m := 512) (j := 40448) (n := 512) (l := 1024) (v₁ :=
      3653712272732) (s₁ := 1020898163554349104) (v₂ := 5794208416981) (s₂ := 1016197963103690711)
      (by decide) (by decide) (by decide) (by decide) check39936 check40448

/-- Combine the checked bounds for grid indices 38912 through 40960. -/
private theorem abs_bound_3276838912_40960 :
    let p := refinedAbsBlock 38912 (refinedSplineSample 38912) 2048
    p.1 ≤ 11650422837396 ∧ p.2.1 ≤ 4084397191439298544 := by
  exact
    refined_abs_bounds_join (i := 38912) (m := 1024) (j := 39936) (n := 1024) (l := 2048) (v₁ :=
      2202502147683) (s₁ := 2047301064781258729) (v₂ := 9447920689713) (s₂ := 2037096126658039815)
      (by decide) (by decide) (by decide) (by decide) abs_bound_3276838912_39936
      abs_bound_3276839936_40960

/-- Combine the checked bounds for grid indices 36864 through 40960. -/
private theorem abs_bound_3276836864_40960 :
    let p := refinedAbsBlock 36864 (refinedSplineSample 36864) 4096
    p.1 ≤ 34342291707145 ∧ p.2.1 ≤ 8144035508039870268 := by
  exact
    refined_abs_bounds_join (i := 36864) (m := 2048) (j := 38912) (n := 2048) (l := 4096) (v₁ :=
      22691868869749) (s₁ := 4059638316600571724) (v₂ := 11650422837396) (s₂ := 4084397191439298544)
      (by decide) (by decide) (by decide) (by decide) abs_bound_3276836864_38912
      abs_bound_3276838912_40960

/-- Combine the checked bounds for grid indices 32768 through 40960. -/
public theorem abs_bound_32768 :
    let p := refinedAbsBlock 32768 (refinedSplineSample 32768) 8192
    p.1 ≤ 174720232196092 ∧ p.2.1 ≤ 15662326434565697873 := by
  exact
    refined_abs_bounds_join (i := 32768) (m := 4096) (j := 36864) (n := 4096) (l := 8192) (v₁ :=
      140377940488947) (s₁ := 7518290926525827605) (v₂ := 34342291707145) (s₂ :=
      8144035508039870268) (by decide) (by decide) (by decide) (by decide)
      abs_bound_3276832768_36864 abs_bound_3276836864_40960

end PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert
