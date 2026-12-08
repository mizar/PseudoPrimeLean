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

/-- Check the partition between grid indices 40960 and 41472. -/
private theorem check40960 :
    let p := refinedAbsBlock 40960 (refinedSplineSample 40960) 512
    p.1 ≤ 7953219636012 ∧ p.2.1 ≤ 1009296047529293970 := by
  exact
    refined_cubic_check_sound (i := 40960) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 41472 and 41984. -/
private theorem check41472 :
    let p := refinedAbsBlock 41472 (refinedSplineSample 41472) 512
    p.1 ≤ 10106035256494 ∧ p.2.1 ≤ 1000183340041006994 := by
  exact
    refined_cubic_check_sound (i := 41472) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 41984 and 42496. -/
private theorem check41984 :
    let p := refinedAbsBlock 41984 (refinedSplineSample 41984) 512
    p.1 ≤ 12210692225648 ∧ p.2.1 ≤ 988883522093495567 := by
  exact
    refined_cubic_check_sound (i := 41984) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 42496 and 43008. -/
private theorem check42496 :
    let p := refinedAbsBlock 42496 (refinedSplineSample 42496) 512
    p.1 ≤ 14210058239435 ∧ p.2.1 ≤ 975470524353589249 := by
  exact
    refined_cubic_check_sound (i := 42496) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 43008 and 43520. -/
private theorem check43008 :
    let p := refinedAbsBlock 43008 (refinedSplineSample 43008) 512
    p.1 ≤ 16039115596291 ∧ p.2.1 ≤ 960081112824853743 := by
  exact
    refined_cubic_check_sound (i := 43008) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 43520 and 44032. -/
private theorem check43520 :
    let p := refinedAbsBlock 43520 (refinedSplineSample 43520) 512
    p.1 ≤ 17634844821645 ∧ p.2.1 ≤ 942918527021935221 := by
  exact
    refined_cubic_check_sound (i := 43520) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 44032 and 44544. -/
private theorem check44032 :
    let p := refinedAbsBlock 44032 (refinedSplineSample 44032) 512
    p.1 ≤ 18944476837066 ∧ p.2.1 ≤ 924246558920762459 := by
  exact
    refined_cubic_check_sound (i := 44032) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 44544 and 45056. -/
private theorem check44544 :
    let p := refinedAbsBlock 44544 (refinedSplineSample 44544) 512
    p.1 ≤ 19932453462972 ∧ p.2.1 ≤ 904375738248314462 := by
  exact
    refined_cubic_check_sound (i := 44544) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 45056 and 45568. -/
private theorem check45056 :
    let p := refinedAbsBlock 45056 (refinedSplineSample 45056) 512
    p.1 ≤ 20580884101208 ∧ p.2.1 ≤ 883644956982792041 := by
  exact
    refined_cubic_check_sound (i := 45056) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 45568 and 46080. -/
private theorem check45568 :
    let p := refinedAbsBlock 45568 (refinedSplineSample 45568) 512
    p.1 ≤ 20890758686785 ∧ p.2.1 ≤ 862403092981026463 := by
  exact
    refined_cubic_check_sound (i := 45568) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 46080 and 46592. -/
private theorem check46080 :
    let p := refinedAbsBlock 46080 (refinedSplineSample 46080) 512
    p.1 ≤ 20883378134909 ∧ p.2.1 ≤ 840989062624311142 := by
  exact
    refined_cubic_check_sound (i := 46080) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 46592 and 47104. -/
private theorem check46592 :
    let p := refinedAbsBlock 46592 (refinedSplineSample 46592) 512
    p.1 ≤ 20602264771280 ∧ p.2.1 ≤ 819710069052196710 := by
  exact
    refined_cubic_check_sound (i := 46592) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 47104 and 47616. -/
private theorem check47104 :
    let p := refinedAbsBlock 47104 (refinedSplineSample 47104) 512
    p.1 ≤ 20110454138466 ∧ p.2.1 ≤ 798819505147540763 := by
  exact
    refined_cubic_check_sound (i := 47104) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 47616 and 48128. -/
private theorem check47616 :
    let p := refinedAbsBlock 47616 (refinedSplineSample 47616) 512
    p.1 ≤ 19484052543465 ∧ p.2.1 ≤ 778499724063527414 := by
  exact
    refined_cubic_check_sound (i := 47616) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 48128 and 48640. -/
private theorem check48128 :
    let p := refinedAbsBlock 48128 (refinedSplineSample 48128) 512
    p.1 ≤ 18803150129717 ∧ p.2.1 ≤ 758852419600461382 := by
  exact
    refined_cubic_check_sound (i := 48128) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 48640 and 49152. -/
private theorem check48640 :
    let p := refinedAbsBlock 48640 (refinedSplineSample 48640) 512
    p.1 ≤ 18138763673001 ∧ p.2.1 ≤ 739900181479922625 := by
  exact
    refined_cubic_check_sound (i := 48640) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Combine the checked bounds for grid indices 40960 through 41984. -/
private theorem abs_bound_4096040960_41984 :
    let p := refinedAbsBlock 40960 (refinedSplineSample 40960) 1024
    p.1 ≤ 18059254892506 ∧ p.2.1 ≤ 2009479387570300964 := by
  exact
    refined_abs_bounds_join (i := 40960) (m := 512) (j := 41472) (n := 512) (l := 1024) (v₁ :=
      7953219636012) (s₁ := 1009296047529293970) (v₂ := 10106035256494) (s₂ := 1000183340041006994)
      (by decide) (by decide) (by decide) (by decide) check40960 check41472

/-- Combine the checked bounds for grid indices 41984 through 43008. -/
private theorem abs_bound_4096041984_43008 :
    let p := refinedAbsBlock 41984 (refinedSplineSample 41984) 1024
    p.1 ≤ 26420750465083 ∧ p.2.1 ≤ 1964354046447084816 := by
  exact
    refined_abs_bounds_join (i := 41984) (m := 512) (j := 42496) (n := 512) (l := 1024) (v₁ :=
      12210692225648) (s₁ := 988883522093495567) (v₂ := 14210058239435) (s₂ := 975470524353589249)
      (by decide) (by decide) (by decide) (by decide) check41984 check42496

/-- Combine the checked bounds for grid indices 40960 through 43008. -/
private theorem abs_bound_4096040960_43008 :
    let p := refinedAbsBlock 40960 (refinedSplineSample 40960) 2048
    p.1 ≤ 44480005357589 ∧ p.2.1 ≤ 3973833434017385780 := by
  exact
    refined_abs_bounds_join (i := 40960) (m := 1024) (j := 41984) (n := 1024) (l := 2048) (v₁ :=
      18059254892506) (s₁ := 2009479387570300964) (v₂ := 26420750465083) (s₂ := 1964354046447084816)
      (by decide) (by decide) (by decide) (by decide) abs_bound_4096040960_41984
      abs_bound_4096041984_43008

/-- Combine the checked bounds for grid indices 43008 through 44032. -/
private theorem abs_bound_4096043008_44032 :
    let p := refinedAbsBlock 43008 (refinedSplineSample 43008) 1024
    p.1 ≤ 33673960417936 ∧ p.2.1 ≤ 1902999639846788964 := by
  exact
    refined_abs_bounds_join (i := 43008) (m := 512) (j := 43520) (n := 512) (l := 1024) (v₁ :=
      16039115596291) (s₁ := 960081112824853743) (v₂ := 17634844821645) (s₂ := 942918527021935221)
      (by decide) (by decide) (by decide) (by decide) check43008 check43520

/-- Combine the checked bounds for grid indices 44032 through 45056. -/
private theorem abs_bound_4096044032_45056 :
    let p := refinedAbsBlock 44032 (refinedSplineSample 44032) 1024
    p.1 ≤ 38876930300038 ∧ p.2.1 ≤ 1828622297169076921 := by
  exact
    refined_abs_bounds_join (i := 44032) (m := 512) (j := 44544) (n := 512) (l := 1024) (v₁ :=
      18944476837066) (s₁ := 924246558920762459) (v₂ := 19932453462972) (s₂ := 904375738248314462)
      (by decide) (by decide) (by decide) (by decide) check44032 check44544

/-- Combine the checked bounds for grid indices 43008 through 45056. -/
private theorem abs_bound_4096043008_45056 :
    let p := refinedAbsBlock 43008 (refinedSplineSample 43008) 2048
    p.1 ≤ 72550890717974 ∧ p.2.1 ≤ 3731621937015865885 := by
  exact
    refined_abs_bounds_join (i := 43008) (m := 1024) (j := 44032) (n := 1024) (l := 2048) (v₁ :=
      33673960417936) (s₁ := 1902999639846788964) (v₂ := 38876930300038) (s₂ := 1828622297169076921)
      (by decide) (by decide) (by decide) (by decide) abs_bound_4096043008_44032
      abs_bound_4096044032_45056

/-- Combine the checked bounds for grid indices 40960 through 45056. -/
private theorem abs_bound_4096040960_45056 :
    let p := refinedAbsBlock 40960 (refinedSplineSample 40960) 4096
    p.1 ≤ 117030896075563 ∧ p.2.1 ≤ 7705455371033251665 := by
  exact
    refined_abs_bounds_join (i := 40960) (m := 2048) (j := 43008) (n := 2048) (l := 4096) (v₁ :=
      44480005357589) (s₁ := 3973833434017385780) (v₂ := 72550890717974) (s₂ := 3731621937015865885)
      (by decide) (by decide) (by decide) (by decide) abs_bound_4096040960_43008
      abs_bound_4096043008_45056

/-- Combine the checked bounds for grid indices 45056 through 46080. -/
private theorem abs_bound_4096045056_46080 :
    let p := refinedAbsBlock 45056 (refinedSplineSample 45056) 1024
    p.1 ≤ 41471642787993 ∧ p.2.1 ≤ 1746048049963818504 := by
  exact
    refined_abs_bounds_join (i := 45056) (m := 512) (j := 45568) (n := 512) (l := 1024) (v₁ :=
      20580884101208) (s₁ := 883644956982792041) (v₂ := 20890758686785) (s₂ := 862403092981026463)
      (by decide) (by decide) (by decide) (by decide) check45056 check45568

/-- Combine the checked bounds for grid indices 46080 through 47104. -/
private theorem abs_bound_4096046080_47104 :
    let p := refinedAbsBlock 46080 (refinedSplineSample 46080) 1024
    p.1 ≤ 41485642906189 ∧ p.2.1 ≤ 1660699131676507852 := by
  exact
    refined_abs_bounds_join (i := 46080) (m := 512) (j := 46592) (n := 512) (l := 1024) (v₁ :=
      20883378134909) (s₁ := 840989062624311142) (v₂ := 20602264771280) (s₂ := 819710069052196710)
      (by decide) (by decide) (by decide) (by decide) check46080 check46592

/-- Combine the checked bounds for grid indices 45056 through 47104. -/
private theorem abs_bound_4096045056_47104 :
    let p := refinedAbsBlock 45056 (refinedSplineSample 45056) 2048
    p.1 ≤ 82957285694182 ∧ p.2.1 ≤ 3406747181640326356 := by
  exact
    refined_abs_bounds_join (i := 45056) (m := 1024) (j := 46080) (n := 1024) (l := 2048) (v₁ :=
      41471642787993) (s₁ := 1746048049963818504) (v₂ := 41485642906189) (s₂ := 1660699131676507852)
      (by decide) (by decide) (by decide) (by decide) abs_bound_4096045056_46080
      abs_bound_4096046080_47104

/-- Combine the checked bounds for grid indices 47104 through 48128. -/
private theorem abs_bound_4096047104_48128 :
    let p := refinedAbsBlock 47104 (refinedSplineSample 47104) 1024
    p.1 ≤ 39594506681931 ∧ p.2.1 ≤ 1577319229211068177 := by
  exact
    refined_abs_bounds_join (i := 47104) (m := 512) (j := 47616) (n := 512) (l := 1024) (v₁ :=
      20110454138466) (s₁ := 798819505147540763) (v₂ := 19484052543465) (s₂ := 778499724063527414)
      (by decide) (by decide) (by decide) (by decide) check47104 check47616

/-- Combine the checked bounds for grid indices 48128 through 49152. -/
private theorem abs_bound_4096048128_49152 :
    let p := refinedAbsBlock 48128 (refinedSplineSample 48128) 1024
    p.1 ≤ 36941913802718 ∧ p.2.1 ≤ 1498752601080384007 := by
  exact
    refined_abs_bounds_join (i := 48128) (m := 512) (j := 48640) (n := 512) (l := 1024) (v₁ :=
      18803150129717) (s₁ := 758852419600461382) (v₂ := 18138763673001) (s₂ := 739900181479922625)
      (by decide) (by decide) (by decide) (by decide) check48128 check48640

/-- Combine the checked bounds for grid indices 47104 through 49152. -/
private theorem abs_bound_4096047104_49152 :
    let p := refinedAbsBlock 47104 (refinedSplineSample 47104) 2048
    p.1 ≤ 76536420484649 ∧ p.2.1 ≤ 3076071830291452184 := by
  exact
    refined_abs_bounds_join (i := 47104) (m := 1024) (j := 48128) (n := 1024) (l := 2048) (v₁ :=
      39594506681931) (s₁ := 1577319229211068177) (v₂ := 36941913802718) (s₂ := 1498752601080384007)
      (by decide) (by decide) (by decide) (by decide) abs_bound_4096047104_48128
      abs_bound_4096048128_49152

/-- Combine the checked bounds for grid indices 45056 through 49152. -/
private theorem abs_bound_4096045056_49152 :
    let p := refinedAbsBlock 45056 (refinedSplineSample 45056) 4096
    p.1 ≤ 159493706178831 ∧ p.2.1 ≤ 6482819011931778540 := by
  exact
    refined_abs_bounds_join (i := 45056) (m := 2048) (j := 47104) (n := 2048) (l := 4096) (v₁ :=
      82957285694182) (s₁ := 3406747181640326356) (v₂ := 76536420484649) (s₂ := 3076071830291452184)
      (by decide) (by decide) (by decide) (by decide) abs_bound_4096045056_47104
      abs_bound_4096047104_49152

/-- Combine the checked bounds for grid indices 40960 through 49152. -/
public theorem abs_bound_40960 :
    let p := refinedAbsBlock 40960 (refinedSplineSample 40960) 8192
    p.1 ≤ 276524602254394 ∧ p.2.1 ≤ 14188274382965030205 := by
  exact
    refined_abs_bounds_join (i := 40960) (m := 4096) (j := 45056) (n := 4096) (l := 8192) (v₁ :=
      117030896075563) (s₁ := 7705455371033251665) (v₂ := 159493706178831) (s₂ :=
      6482819011931778540) (by decide) (by decide) (by decide) (by decide)
      abs_bound_4096040960_45056 abs_bound_4096045056_49152

end PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert
