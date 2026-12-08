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

/-- Check the partition between grid indices 16384 and 16896. -/
private theorem check16384 :
    let p := refinedAbsBlock 16384 (refinedSplineSample 16384) 512
    p.1 ≤ 728369995493 ∧ p.2.1 ≤ 2541221719508702 := by
  exact
    refined_cubic_check_sound (i := 16384) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 16896 and 17408. -/
private theorem check16896 :
    let p := refinedAbsBlock 16896 (refinedSplineSample 16896) 512
    p.1 ≤ 2241991269761 ∧ p.2.1 ≤ 1147892543754428 := by
  exact
    refined_cubic_check_sound (i := 16896) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 17408 and 17920. -/
private theorem check17408 :
    let p := refinedAbsBlock 17408 (refinedSplineSample 17408) 512
    p.1 ≤ 3538705597606 ∧ p.2.1 ≤ 2245062080691059 := by
  exact
    refined_cubic_check_sound (i := 17408) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 17920 and 18432. -/
private theorem check17920 :
    let p := refinedAbsBlock 17920 (refinedSplineSample 17920) 512
    p.1 ≤ 4091654453725 ∧ p.2.1 ≤ 6269591145977745 := by
  exact
    refined_cubic_check_sound (i := 17920) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 18432 and 18944. -/
private theorem check18432 :
    let p := refinedAbsBlock 18432 (refinedSplineSample 18432) 512
    p.1 ≤ 3453092963536 ∧ p.2.1 ≤ 10207149165910423 := by
  exact
    refined_cubic_check_sound (i := 18432) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 18944 and 19456. -/
private theorem check18944 :
    let p := refinedAbsBlock 18944 (refinedSplineSample 18944) 512
    p.1 ≤ 1360377280537 ∧ p.2.1 ≤ 12661582890964621 := by
  exact
    refined_cubic_check_sound (i := 18944) (parts :=
      [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 17, 8, 4, 2, 1, 1, 1, 30]) (by decide +kernel)

/-- Check the partition between grid indices 19456 and 19968. -/
private theorem check19456 :
    let p := refinedAbsBlock 19456 (refinedSplineSample 19456) 512
    p.1 ≤ 2234194119413 ∧ p.2.1 ≤ 12381590848933225 := by
  exact
    refined_cubic_check_sound (i := 19456) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 19968 and 20480. -/
private theorem check19968 :
    let p := refinedAbsBlock 19968 (refinedSplineSample 19968) 512
    p.1 ≤ 7084213200377 ∧ p.2.1 ≤ 8009610099782689 := by
  exact
    refined_cubic_check_sound (i := 19968) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 20480 and 20992. -/
private theorem check20480 :
    let p := refinedAbsBlock 20480 (refinedSplineSample 20480) 512
    p.1 ≤ 12848419871317 ∧ p.2.1 ≤ 4476653500490631 := by
  exact
    refined_cubic_check_sound (i := 20480) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 20992 and 21504. -/
private theorem check20992 :
    let p := refinedAbsBlock 20992 (refinedSplineSample 20992) 512
    p.1 ≤ 19085784711859 ∧ p.2.1 ≤ 20115861280102222 := by
  exact
    refined_cubic_check_sound (i := 20992) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 21504 and 22016. -/
private theorem check21504 :
    let p := refinedAbsBlock 21504 (refinedSplineSample 21504) 512
    p.1 ≤ 25364457503978 ∧ p.2.1 ≤ 43283902448833632 := by
  exact
    refined_cubic_check_sound (i := 21504) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 22016 and 22528. -/
private theorem check22016 :
    let p := refinedAbsBlock 22016 (refinedSplineSample 22016) 512
    p.1 ≤ 31311547483603 ∧ p.2.1 ≤ 72718813962169654 := by
  exact
    refined_cubic_check_sound (i := 22016) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 22528 and 23040. -/
private theorem check22528 :
    let p := refinedAbsBlock 22528 (refinedSplineSample 22528) 512
    p.1 ≤ 36582161318879 ∧ p.2.1 ≤ 107883188628370110 := by
  exact
    refined_cubic_check_sound (i := 22528) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 23040 and 23552. -/
private theorem check23040 :
    let p := refinedAbsBlock 23040 (refinedSplineSample 23040) 512
    p.1 ≤ 40855717664912 ∧ p.2.1 ≤ 147896552203480259 := by
  exact
    refined_cubic_check_sound (i := 23040) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 23552 and 24064. -/
private theorem check23552 :
    let p := refinedAbsBlock 23552 (refinedSplineSample 23552) 512
    p.1 ≤ 43885586310493 ∧ p.2.1 ≤ 191586163865731500 := by
  exact
    refined_cubic_check_sound (i := 23552) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 24064 and 24576. -/
private theorem check24064 :
    let p := refinedAbsBlock 24064 (refinedSplineSample 24064) 512
    p.1 ≤ 45571957132185 ∧ p.2.1 ≤ 237606967187566967 := by
  exact
    refined_cubic_check_sound (i := 24064) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Combine the checked bounds for grid indices 16384 through 17408. -/
private theorem abs_bound_1638416384_17408 :
    let p := refinedAbsBlock 16384 (refinedSplineSample 16384) 1024
    p.1 ≤ 2970361265254 ∧ p.2.1 ≤ 3689114263263130 := by
  exact
    refined_abs_bounds_join (i := 16384) (m := 512) (j := 16896) (n := 512) (l := 1024) (v₁ :=
      728369995493) (s₁ := 2541221719508702) (v₂ := 2241991269761) (s₂ := 1147892543754428)
      (by decide) (by decide) (by decide) (by decide) check16384 check16896

/-- Combine the checked bounds for grid indices 17408 through 18432. -/
private theorem abs_bound_1638417408_18432 :
    let p := refinedAbsBlock 17408 (refinedSplineSample 17408) 1024
    p.1 ≤ 7630360051331 ∧ p.2.1 ≤ 8514653226668804 := by
  exact
    refined_abs_bounds_join (i := 17408) (m := 512) (j := 17920) (n := 512) (l := 1024) (v₁ :=
      3538705597606) (s₁ := 2245062080691059) (v₂ := 4091654453725) (s₂ := 6269591145977745)
      (by decide) (by decide) (by decide) (by decide) check17408 check17920

/-- Combine the checked bounds for grid indices 16384 through 18432. -/
private theorem abs_bound_1638416384_18432 :
    let p := refinedAbsBlock 16384 (refinedSplineSample 16384) 2048
    p.1 ≤ 10600721316585 ∧ p.2.1 ≤ 12203767489931934 := by
  exact
    refined_abs_bounds_join (i := 16384) (m := 1024) (j := 17408) (n := 1024) (l := 2048) (v₁ :=
      2970361265254) (s₁ := 3689114263263130) (v₂ := 7630360051331) (s₂ := 8514653226668804)
      (by decide) (by decide) (by decide) (by decide) abs_bound_1638416384_17408
      abs_bound_1638417408_18432

/-- Combine the checked bounds for grid indices 18432 through 19456. -/
private theorem abs_bound_1638418432_19456 :
    let p := refinedAbsBlock 18432 (refinedSplineSample 18432) 1024
    p.1 ≤ 4813470244073 ∧ p.2.1 ≤ 22868732056875044 := by
  exact
    refined_abs_bounds_join (i := 18432) (m := 512) (j := 18944) (n := 512) (l := 1024) (v₁ :=
      3453092963536) (s₁ := 10207149165910423) (v₂ := 1360377280537) (s₂ := 12661582890964621)
      (by decide) (by decide) (by decide) (by decide) check18432 check18944

/-- Combine the checked bounds for grid indices 19456 through 20480. -/
private theorem abs_bound_1638419456_20480 :
    let p := refinedAbsBlock 19456 (refinedSplineSample 19456) 1024
    p.1 ≤ 9318407319790 ∧ p.2.1 ≤ 20391200948715914 := by
  exact
    refined_abs_bounds_join (i := 19456) (m := 512) (j := 19968) (n := 512) (l := 1024) (v₁ :=
      2234194119413) (s₁ := 12381590848933225) (v₂ := 7084213200377) (s₂ := 8009610099782689)
      (by decide) (by decide) (by decide) (by decide) check19456 check19968

/-- Combine the checked bounds for grid indices 18432 through 20480. -/
private theorem abs_bound_1638418432_20480 :
    let p := refinedAbsBlock 18432 (refinedSplineSample 18432) 2048
    p.1 ≤ 14131877563863 ∧ p.2.1 ≤ 43259933005590958 := by
  exact
    refined_abs_bounds_join (i := 18432) (m := 1024) (j := 19456) (n := 1024) (l := 2048) (v₁ :=
      4813470244073) (s₁ := 22868732056875044) (v₂ := 9318407319790) (s₂ := 20391200948715914)
      (by decide) (by decide) (by decide) (by decide) abs_bound_1638418432_19456
      abs_bound_1638419456_20480

/-- Combine the checked bounds for grid indices 16384 through 20480. -/
private theorem abs_bound_1638416384_20480 :
    let p := refinedAbsBlock 16384 (refinedSplineSample 16384) 4096
    p.1 ≤ 24732598880448 ∧ p.2.1 ≤ 55463700495522892 := by
  exact
    refined_abs_bounds_join (i := 16384) (m := 2048) (j := 18432) (n := 2048) (l := 4096) (v₁ :=
      10600721316585) (s₁ := 12203767489931934) (v₂ := 14131877563863) (s₂ := 43259933005590958)
      (by decide) (by decide) (by decide) (by decide) abs_bound_1638416384_18432
      abs_bound_1638418432_20480

/-- Combine the checked bounds for grid indices 20480 through 21504. -/
private theorem abs_bound_1638420480_21504 :
    let p := refinedAbsBlock 20480 (refinedSplineSample 20480) 1024
    p.1 ≤ 31934204583176 ∧ p.2.1 ≤ 24592514780592853 := by
  exact
    refined_abs_bounds_join (i := 20480) (m := 512) (j := 20992) (n := 512) (l := 1024) (v₁ :=
      12848419871317) (s₁ := 4476653500490631) (v₂ := 19085784711859) (s₂ := 20115861280102222)
      (by decide) (by decide) (by decide) (by decide) check20480 check20992

/-- Combine the checked bounds for grid indices 21504 through 22528. -/
private theorem abs_bound_1638421504_22528 :
    let p := refinedAbsBlock 21504 (refinedSplineSample 21504) 1024
    p.1 ≤ 56676004987581 ∧ p.2.1 ≤ 116002716411003286 := by
  exact
    refined_abs_bounds_join (i := 21504) (m := 512) (j := 22016) (n := 512) (l := 1024) (v₁ :=
      25364457503978) (s₁ := 43283902448833632) (v₂ := 31311547483603) (s₂ := 72718813962169654)
      (by decide) (by decide) (by decide) (by decide) check21504 check22016

/-- Combine the checked bounds for grid indices 20480 through 22528. -/
private theorem abs_bound_1638420480_22528 :
    let p := refinedAbsBlock 20480 (refinedSplineSample 20480) 2048
    p.1 ≤ 88610209570757 ∧ p.2.1 ≤ 140595231191596139 := by
  exact
    refined_abs_bounds_join (i := 20480) (m := 1024) (j := 21504) (n := 1024) (l := 2048) (v₁ :=
      31934204583176) (s₁ := 24592514780592853) (v₂ := 56676004987581) (s₂ := 116002716411003286)
      (by decide) (by decide) (by decide) (by decide) abs_bound_1638420480_21504
      abs_bound_1638421504_22528

/-- Combine the checked bounds for grid indices 22528 through 23552. -/
private theorem abs_bound_1638422528_23552 :
    let p := refinedAbsBlock 22528 (refinedSplineSample 22528) 1024
    p.1 ≤ 77437878983791 ∧ p.2.1 ≤ 255779740831850369 := by
  exact
    refined_abs_bounds_join (i := 22528) (m := 512) (j := 23040) (n := 512) (l := 1024) (v₁ :=
      36582161318879) (s₁ := 107883188628370110) (v₂ := 40855717664912) (s₂ := 147896552203480259)
      (by decide) (by decide) (by decide) (by decide) check22528 check23040

/-- Combine the checked bounds for grid indices 23552 through 24576. -/
private theorem abs_bound_1638423552_24576 :
    let p := refinedAbsBlock 23552 (refinedSplineSample 23552) 1024
    p.1 ≤ 89457543442678 ∧ p.2.1 ≤ 429193131053298467 := by
  exact
    refined_abs_bounds_join (i := 23552) (m := 512) (j := 24064) (n := 512) (l := 1024) (v₁ :=
      43885586310493) (s₁ := 191586163865731500) (v₂ := 45571957132185) (s₂ := 237606967187566967)
      (by decide) (by decide) (by decide) (by decide) check23552 check24064

/-- Combine the checked bounds for grid indices 22528 through 24576. -/
private theorem abs_bound_1638422528_24576 :
    let p := refinedAbsBlock 22528 (refinedSplineSample 22528) 2048
    p.1 ≤ 166895422426469 ∧ p.2.1 ≤ 684972871885148836 := by
  exact
    refined_abs_bounds_join (i := 22528) (m := 1024) (j := 23552) (n := 1024) (l := 2048) (v₁ :=
      77437878983791) (s₁ := 255779740831850369) (v₂ := 89457543442678) (s₂ := 429193131053298467)
      (by decide) (by decide) (by decide) (by decide) abs_bound_1638422528_23552
      abs_bound_1638423552_24576

/-- Combine the checked bounds for grid indices 20480 through 24576. -/
private theorem abs_bound_1638420480_24576 :
    let p := refinedAbsBlock 20480 (refinedSplineSample 20480) 4096
    p.1 ≤ 255505631997226 ∧ p.2.1 ≤ 825568103076744975 := by
  exact
    refined_abs_bounds_join (i := 20480) (m := 2048) (j := 22528) (n := 2048) (l := 4096) (v₁ :=
      88610209570757) (s₁ := 140595231191596139) (v₂ := 166895422426469) (s₂ := 684972871885148836)
      (by decide) (by decide) (by decide) (by decide) abs_bound_1638420480_22528
      abs_bound_1638422528_24576

/-- Combine the checked bounds for grid indices 16384 through 24576. -/
public theorem abs_bound_16384 :
    let p := refinedAbsBlock 16384 (refinedSplineSample 16384) 8192
    p.1 ≤ 280238230877674 ∧ p.2.1 ≤ 881031803572267867 := by
  exact
    refined_abs_bounds_join (i := 16384) (m := 4096) (j := 20480) (n := 4096) (l := 8192) (v₁ :=
      24732598880448) (s₁ := 55463700495522892) (v₂ := 255505631997226) (s₂ := 825568103076744975)
      (by decide) (by decide) (by decide) (by decide) abs_bound_1638416384_20480
      abs_bound_1638420480_24576

end PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert
