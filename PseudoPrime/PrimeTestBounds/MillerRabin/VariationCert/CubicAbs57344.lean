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

/-- Check the partition between grid indices 57344 and 57856. -/
private theorem check57344 :
    let p := refinedAbsBlock 57344 (refinedSplineSample 57344) 512
    p.1 ≤ 11799062994294 ∧ p.2.1 ≤ 484029367314454835 := by
  exact
    refined_cubic_check_sound (i := 57344) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 57856 and 58368. -/
private theorem check57856 :
    let p := refinedAbsBlock 57856 (refinedSplineSample 57856) 512
    p.1 ≤ 11507442670873 ∧ p.2.1 ≤ 472078647737971004 := by
  exact
    refined_cubic_check_sound (i := 57856) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 58368 and 58880. -/
private theorem check58368 :
    let p := refinedAbsBlock 58368 (refinedSplineSample 58368) 512
    p.1 ≤ 11222955785784 ∧ p.2.1 ≤ 460423474209728622 := by
  exact
    refined_cubic_check_sound (i := 58368) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 58880 and 59392. -/
private theorem check58880 :
    let p := refinedAbsBlock 58880 (refinedSplineSample 58880) 512
    p.1 ≤ 10946349641921 ∧ p.2.1 ≤ 449055919056024651 := by
  exact
    refined_cubic_check_sound (i := 58880) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 59392 and 59904. -/
private theorem check59392 :
    let p := refinedAbsBlock 59392 (refinedSplineSample 59392) 512
    p.1 ≤ 10676176714147 ∧ p.2.1 ≤ 437968714010219974 := by
  exact
    refined_cubic_check_sound (i := 59392) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 59904 and 60416. -/
private theorem check59904 :
    let p := refinedAbsBlock 59904 (refinedSplineSample 59904) 512
    p.1 ≤ 10412589677872 ∧ p.2.1 ≤ 427155206505121998 := by
  exact
    refined_cubic_check_sound (i := 59904) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 60416 and 60928. -/
private theorem check60416 :
    let p := refinedAbsBlock 60416 (refinedSplineSample 60416) 512
    p.1 ≤ 10155424494262 ∧ p.2.1 ≤ 416608713203755212 := by
  exact
    refined_cubic_check_sound (i := 60416) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 60928 and 61440. -/
private theorem check60928 :
    let p := refinedAbsBlock 60928 (refinedSplineSample 60928) 512
    p.1 ≤ 9904624831430 ∧ p.2.1 ≤ 406322705832683686 := by
  exact
    refined_cubic_check_sound (i := 60928) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 61440 and 61952. -/
private theorem check61440 :
    let p := refinedAbsBlock 61440 (refinedSplineSample 61440) 512
    p.1 ≤ 9660171517487 ∧ p.2.1 ≤ 396290649280887268 := by
  exact
    refined_cubic_check_sound (i := 61440) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 61952 and 62464. -/
private theorem check61952 :
    let p := refinedAbsBlock 61952 (refinedSplineSample 61952) 512
    p.1 ≤ 9421748366237 ∧ p.2.1 ≤ 386506176252055782 := by
  exact
    refined_cubic_check_sound (i := 61952) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 62464 and 62976. -/
private theorem check62464 :
    let p := refinedAbsBlock 62464 (refinedSplineSample 62464) 512
    p.1 ≤ 9189081662276 ∧ p.2.1 ≤ 376963252494249301 := by
  exact
    refined_cubic_check_sound (i := 62464) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 62976 and 63488. -/
private theorem check62976 :
    let p := refinedAbsBlock 62976 (refinedSplineSample 62976) 512
    p.1 ≤ 8962157754121 ∧ p.2.1 ≤ 367656004140929210 := by
  exact
    refined_cubic_check_sound (i := 62976) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 63488 and 64000. -/
private theorem check63488 :
    let p := refinedAbsBlock 63488 (refinedSplineSample 63488) 512
    p.1 ≤ 8740902238251 ∧ p.2.1 ≤ 358578565231420758 := by
  exact
    refined_cubic_check_sound (i := 63488) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 64000 and 64512. -/
private theorem check64000 :
    let p := refinedAbsBlock 64000 (refinedSplineSample 64000) 512
    p.1 ≤ 8525109480666 ∧ p.2.1 ≤ 349725220278213952 := by
  exact
    refined_cubic_check_sound (i := 64000) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 64512 and 65024. -/
private theorem check64512 :
    let p := refinedAbsBlock 64512 (refinedSplineSample 64512) 512
    p.1 ≤ 8314610909047 ∧ p.2.1 ≤ 341090462770160558 := by
  exact
    refined_cubic_check_sound (i := 64512) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 65024 and 65536. -/
private theorem check65024 :
    let p := refinedAbsBlock 65024 (refinedSplineSample 65024) 512
    p.1 ≤ 8109309060269 ∧ p.2.1 ≤ 332668910376415133 := by
  exact
    refined_cubic_check_sound (i := 65024) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Combine the checked bounds for grid indices 57344 through 58368. -/
private theorem abs_bound_5734457344_58368 :
    let p := refinedAbsBlock 57344 (refinedSplineSample 57344) 1024
    p.1 ≤ 23306505665167 ∧ p.2.1 ≤ 956108015052425839 := by
  exact
    refined_abs_bounds_join (i := 57344) (m := 512) (j := 57856) (n := 512) (l := 1024) (v₁ :=
      11799062994294) (s₁ := 484029367314454835) (v₂ := 11507442670873) (s₂ := 472078647737971004)
      (by decide) (by decide) (by decide) (by decide) check57344 check57856

/-- Combine the checked bounds for grid indices 58368 through 59392. -/
private theorem abs_bound_5734458368_59392 :
    let p := refinedAbsBlock 58368 (refinedSplineSample 58368) 1024
    p.1 ≤ 22169305427705 ∧ p.2.1 ≤ 909479393265753273 := by
  exact
    refined_abs_bounds_join (i := 58368) (m := 512) (j := 58880) (n := 512) (l := 1024) (v₁ :=
      11222955785784) (s₁ := 460423474209728622) (v₂ := 10946349641921) (s₂ := 449055919056024651)
      (by decide) (by decide) (by decide) (by decide) check58368 check58880

/-- Combine the checked bounds for grid indices 57344 through 59392. -/
private theorem abs_bound_5734457344_59392 :
    let p := refinedAbsBlock 57344 (refinedSplineSample 57344) 2048
    p.1 ≤ 45475811092872 ∧ p.2.1 ≤ 1865587408318179112 := by
  exact
    refined_abs_bounds_join (i := 57344) (m := 1024) (j := 58368) (n := 1024) (l := 2048) (v₁ :=
      23306505665167) (s₁ := 956108015052425839) (v₂ := 22169305427705) (s₂ := 909479393265753273)
      (by decide) (by decide) (by decide) (by decide) abs_bound_5734457344_58368
      abs_bound_5734458368_59392

/-- Combine the checked bounds for grid indices 59392 through 60416. -/
private theorem abs_bound_5734459392_60416 :
    let p := refinedAbsBlock 59392 (refinedSplineSample 59392) 1024
    p.1 ≤ 21088766392019 ∧ p.2.1 ≤ 865123920515341972 := by
  exact
    refined_abs_bounds_join (i := 59392) (m := 512) (j := 59904) (n := 512) (l := 1024) (v₁ :=
      10676176714147) (s₁ := 437968714010219974) (v₂ := 10412589677872) (s₂ := 427155206505121998)
      (by decide) (by decide) (by decide) (by decide) check59392 check59904

/-- Combine the checked bounds for grid indices 60416 through 61440. -/
private theorem abs_bound_5734460416_61440 :
    let p := refinedAbsBlock 60416 (refinedSplineSample 60416) 1024
    p.1 ≤ 20060049325692 ∧ p.2.1 ≤ 822931419036438898 := by
  exact
    refined_abs_bounds_join (i := 60416) (m := 512) (j := 60928) (n := 512) (l := 1024) (v₁ :=
      10155424494262) (s₁ := 416608713203755212) (v₂ := 9904624831430) (s₂ := 406322705832683686)
      (by decide) (by decide) (by decide) (by decide) check60416 check60928

/-- Combine the checked bounds for grid indices 59392 through 61440. -/
private theorem abs_bound_5734459392_61440 :
    let p := refinedAbsBlock 59392 (refinedSplineSample 59392) 2048
    p.1 ≤ 41148815717711 ∧ p.2.1 ≤ 1688055339551780870 := by
  exact
    refined_abs_bounds_join (i := 59392) (m := 1024) (j := 60416) (n := 1024) (l := 2048) (v₁ :=
      21088766392019) (s₁ := 865123920515341972) (v₂ := 20060049325692) (s₂ := 822931419036438898)
      (by decide) (by decide) (by decide) (by decide) abs_bound_5734459392_60416
      abs_bound_5734460416_61440

/-- Combine the checked bounds for grid indices 57344 through 61440. -/
private theorem abs_bound_5734457344_61440 :
    let p := refinedAbsBlock 57344 (refinedSplineSample 57344) 4096
    p.1 ≤ 86624626810583 ∧ p.2.1 ≤ 3553642747869959982 := by
  exact
    refined_abs_bounds_join (i := 57344) (m := 2048) (j := 59392) (n := 2048) (l := 4096) (v₁ :=
      45475811092872) (s₁ := 1865587408318179112) (v₂ := 41148815717711) (s₂ := 1688055339551780870)
      (by decide) (by decide) (by decide) (by decide) abs_bound_5734457344_59392
      abs_bound_5734459392_61440

/-- Combine the checked bounds for grid indices 61440 through 62464. -/
private theorem abs_bound_5734461440_62464 :
    let p := refinedAbsBlock 61440 (refinedSplineSample 61440) 1024
    p.1 ≤ 19081919883724 ∧ p.2.1 ≤ 782796825532943050 := by
  exact
    refined_abs_bounds_join (i := 61440) (m := 512) (j := 61952) (n := 512) (l := 1024) (v₁ :=
      9660171517487) (s₁ := 396290649280887268) (v₂ := 9421748366237) (s₂ := 386506176252055782)
      (by decide) (by decide) (by decide) (by decide) check61440 check61952

/-- Combine the checked bounds for grid indices 62464 through 63488. -/
private theorem abs_bound_5734462464_63488 :
    let p := refinedAbsBlock 62464 (refinedSplineSample 62464) 1024
    p.1 ≤ 18151239416397 ∧ p.2.1 ≤ 744619256635178511 := by
  exact
    refined_abs_bounds_join (i := 62464) (m := 512) (j := 62976) (n := 512) (l := 1024) (v₁ :=
      9189081662276) (s₁ := 376963252494249301) (v₂ := 8962157754121) (s₂ := 367656004140929210)
      (by decide) (by decide) (by decide) (by decide) check62464 check62976

/-- Combine the checked bounds for grid indices 61440 through 63488. -/
private theorem abs_bound_5734461440_63488 :
    let p := refinedAbsBlock 61440 (refinedSplineSample 61440) 2048
    p.1 ≤ 37233159300121 ∧ p.2.1 ≤ 1527416082168121561 := by
  exact
    refined_abs_bounds_join (i := 61440) (m := 1024) (j := 62464) (n := 1024) (l := 2048) (v₁ :=
      19081919883724) (s₁ := 782796825532943050) (v₂ := 18151239416397) (s₂ := 744619256635178511)
      (by decide) (by decide) (by decide) (by decide) abs_bound_5734461440_62464
      abs_bound_5734462464_63488

/-- Combine the checked bounds for grid indices 63488 through 64512. -/
private theorem abs_bound_5734463488_64512 :
    let p := refinedAbsBlock 63488 (refinedSplineSample 63488) 1024
    p.1 ≤ 17266011718917 ∧ p.2.1 ≤ 708303785509634710 := by
  exact
    refined_abs_bounds_join (i := 63488) (m := 512) (j := 64000) (n := 512) (l := 1024) (v₁ :=
      8740902238251) (s₁ := 358578565231420758) (v₂ := 8525109480666) (s₂ := 349725220278213952)
      (by decide) (by decide) (by decide) (by decide) check63488 check64000

/-- Combine the checked bounds for grid indices 64512 through 65536. -/
private theorem abs_bound_5734464512_65536 :
    let p := refinedAbsBlock 64512 (refinedSplineSample 64512) 1024
    p.1 ≤ 16423919969316 ∧ p.2.1 ≤ 673759373146575691 := by
  exact
    refined_abs_bounds_join (i := 64512) (m := 512) (j := 65024) (n := 512) (l := 1024) (v₁ :=
      8314610909047) (s₁ := 341090462770160558) (v₂ := 8109309060269) (s₂ := 332668910376415133)
      (by decide) (by decide) (by decide) (by decide) check64512 check65024

/-- Combine the checked bounds for grid indices 63488 through 65536. -/
private theorem abs_bound_5734463488_65536 :
    let p := refinedAbsBlock 63488 (refinedSplineSample 63488) 2048
    p.1 ≤ 33689931688233 ∧ p.2.1 ≤ 1382063158656210401 := by
  exact
    refined_abs_bounds_join (i := 63488) (m := 1024) (j := 64512) (n := 1024) (l := 2048) (v₁ :=
      17266011718917) (s₁ := 708303785509634710) (v₂ := 16423919969316) (s₂ := 673759373146575691)
      (by decide) (by decide) (by decide) (by decide) abs_bound_5734463488_64512
      abs_bound_5734464512_65536

/-- Combine the checked bounds for grid indices 61440 through 65536. -/
private theorem abs_bound_5734461440_65536 :
    let p := refinedAbsBlock 61440 (refinedSplineSample 61440) 4096
    p.1 ≤ 70923090988354 ∧ p.2.1 ≤ 2909479240824331962 := by
  exact
    refined_abs_bounds_join (i := 61440) (m := 2048) (j := 63488) (n := 2048) (l := 4096) (v₁ :=
      37233159300121) (s₁ := 1527416082168121561) (v₂ := 33689931688233) (s₂ := 1382063158656210401)
      (by decide) (by decide) (by decide) (by decide) abs_bound_5734461440_63488
      abs_bound_5734463488_65536

/-- Combine the checked bounds for grid indices 57344 through 65536. -/
public theorem abs_bound_57344 :
    let p := refinedAbsBlock 57344 (refinedSplineSample 57344) 8192
    p.1 ≤ 157547717798937 ∧ p.2.1 ≤ 6463121988694291944 := by
  exact
    refined_abs_bounds_join (i := 57344) (m := 4096) (j := 61440) (n := 4096) (l := 8192) (v₁ :=
      86624626810583) (s₁ := 3553642747869959982) (v₂ := 70923090988354) (s₂ := 2909479240824331962)
      (by decide) (by decide) (by decide) (by decide) abs_bound_5734457344_61440
      abs_bound_5734461440_65536

end PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert
