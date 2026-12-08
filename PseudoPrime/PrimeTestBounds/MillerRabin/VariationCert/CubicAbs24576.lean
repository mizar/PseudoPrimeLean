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

/-- Check the partition between grid indices 24576 and 25088. -/
private theorem check24576 :
    let p := refinedAbsBlock 24576 (refinedSplineSample 24576) 512
    p.1 ≤ 45997018787104 ∧ p.2.1 ≤ 284614315155296315 := by
  exact
    refined_cubic_check_sound (i := 24576) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 25088 and 25600. -/
private theorem check25088 :
    let p := refinedAbsBlock 25088 (refinedSplineSample 25088) 512
    p.1 ≤ 45422440218114 ∧ p.2.1 ≤ 331454088882578246 := by
  exact
    refined_cubic_check_sound (i := 25088) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 25600 and 26112. -/
private theorem check25600 :
    let p := refinedAbsBlock 25600 (refinedSplineSample 25600) 512
    p.1 ≤ 44205437563886 ∧ p.2.1 ≤ 377306323288674092 := by
  exact
    refined_cubic_check_sound (i := 25600) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 26112 and 26624. -/
private theorem check26112 :
    let p := refinedAbsBlock 26112 (refinedSplineSample 26112) 512
    p.1 ≤ 42678743226932 ∧ p.2.1 ≤ 421708861390731191 := by
  exact
    refined_cubic_check_sound (i := 26112) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 26624 and 27136. -/
private theorem check26624 :
    let p := refinedAbsBlock 26624 (refinedSplineSample 26624) 512
    p.1 ≤ 41096407914784 ∧ p.2.1 ≤ 464497628707737756 := by
  exact
    refined_cubic_check_sound (i := 26624) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 27136 and 27648. -/
private theorem check27136 :
    let p := refinedAbsBlock 27136 (refinedSplineSample 27136) 512
    p.1 ≤ 39624687398931 ∧ p.2.1 ≤ 505721171091575501 := by
  exact
    refined_cubic_check_sound (i := 27136) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 27648 and 28160. -/
private theorem check27648 :
    let p := refinedAbsBlock 27648 (refinedSplineSample 27648) 512
    p.1 ≤ 38310574078572 ∧ p.2.1 ≤ 545528738944521904 := by
  exact
    refined_cubic_check_sound (i := 27648) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 28160 and 28672. -/
private theorem check28160 :
    let p := refinedAbsBlock 28160 (refinedSplineSample 28160) 512
    p.1 ≤ 37124610987715 ∧ p.2.1 ≤ 584068128221683376 := by
  exact
    refined_cubic_check_sound (i := 28160) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 28672 and 29184. -/
private theorem check28672 :
    let p := refinedAbsBlock 28672 (refinedSplineSample 28672) 512
    p.1 ≤ 36001212521418 ∧ p.2.1 ≤ 621436344232283719 := by
  exact
    refined_cubic_check_sound (i := 28672) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 29184 and 29696. -/
private theorem check29184 :
    let p := refinedAbsBlock 29184 (refinedSplineSample 29184) 512
    p.1 ≤ 34849643648133 ∧ p.2.1 ≤ 657645232405744660 := by
  exact
    refined_cubic_check_sound (i := 29184) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 29696 and 30208. -/
private theorem check29696 :
    let p := refinedAbsBlock 29696 (refinedSplineSample 29696) 512
    p.1 ≤ 33599333288466 ∧ p.2.1 ≤ 692622713340379728 := by
  exact
    refined_cubic_check_sound (i := 29696) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 30208 and 30720. -/
private theorem check30208 :
    let p := refinedAbsBlock 30208 (refinedSplineSample 30208) 512
    p.1 ≤ 32215832479511 ∧ p.2.1 ≤ 726244499688767064 := by
  exact
    refined_cubic_check_sound (i := 30208) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 30720 and 31232. -/
private theorem check30720 :
    let p := refinedAbsBlock 30720 (refinedSplineSample 30720) 512
    p.1 ≤ 30707680895390 ∧ p.2.1 ≤ 758375181592906036 := by
  exact
    refined_cubic_check_sound (i := 30720) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 31232 and 31744. -/
private theorem check31232 :
    let p := refinedAbsBlock 31232 (refinedSplineSample 31232) 512
    p.1 ≤ 29115566245407 ∧ p.2.1 ≤ 788909624852977387 := by
  exact
    refined_cubic_check_sound (i := 31232) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 31744 and 32256. -/
private theorem check31744 :
    let p := refinedAbsBlock 31744 (refinedSplineSample 31744) 512
    p.1 ≤ 27475390766552 ∧ p.2.1 ≤ 817783820389372451 := by
  exact
    refined_cubic_check_sound (i := 31744) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 32256 and 32768. -/
private theorem check32256 :
    let p := refinedAbsBlock 32256 (refinedSplineSample 32256) 512
    p.1 ≤ 25801321043528 ∧ p.2.1 ≤ 844959418591601144 := by
  exact
    refined_cubic_check_sound (i := 32256) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Combine the checked bounds for grid indices 24576 through 25600. -/
private theorem abs_bound_2457624576_25600 :
    let p := refinedAbsBlock 24576 (refinedSplineSample 24576) 1024
    p.1 ≤ 91419459005218 ∧ p.2.1 ≤ 616068404037874561 := by
  exact
    refined_abs_bounds_join (i := 24576) (m := 512) (j := 25088) (n := 512) (l := 1024) (v₁ :=
      45997018787104) (s₁ := 284614315155296315) (v₂ := 45422440218114) (s₂ := 331454088882578246)
      (by decide) (by decide) (by decide) (by decide) check24576 check25088

/-- Combine the checked bounds for grid indices 25600 through 26624. -/
private theorem abs_bound_2457625600_26624 :
    let p := refinedAbsBlock 25600 (refinedSplineSample 25600) 1024
    p.1 ≤ 86884180790818 ∧ p.2.1 ≤ 799015184679405283 := by
  exact
    refined_abs_bounds_join (i := 25600) (m := 512) (j := 26112) (n := 512) (l := 1024) (v₁ :=
      44205437563886) (s₁ := 377306323288674092) (v₂ := 42678743226932) (s₂ := 421708861390731191)
      (by decide) (by decide) (by decide) (by decide) check25600 check26112

/-- Combine the checked bounds for grid indices 24576 through 26624. -/
private theorem abs_bound_2457624576_26624 :
    let p := refinedAbsBlock 24576 (refinedSplineSample 24576) 2048
    p.1 ≤ 178303639796036 ∧ p.2.1 ≤ 1415083588717279844 := by
  exact
    refined_abs_bounds_join (i := 24576) (m := 1024) (j := 25600) (n := 1024) (l := 2048) (v₁ :=
      91419459005218) (s₁ := 616068404037874561) (v₂ := 86884180790818) (s₂ := 799015184679405283)
      (by decide) (by decide) (by decide) (by decide) abs_bound_2457624576_25600
      abs_bound_2457625600_26624

/-- Combine the checked bounds for grid indices 26624 through 27648. -/
private theorem abs_bound_2457626624_27648 :
    let p := refinedAbsBlock 26624 (refinedSplineSample 26624) 1024
    p.1 ≤ 80721095313715 ∧ p.2.1 ≤ 970218799799313257 := by
  exact
    refined_abs_bounds_join (i := 26624) (m := 512) (j := 27136) (n := 512) (l := 1024) (v₁ :=
      41096407914784) (s₁ := 464497628707737756) (v₂ := 39624687398931) (s₂ := 505721171091575501)
      (by decide) (by decide) (by decide) (by decide) check26624 check27136

/-- Combine the checked bounds for grid indices 27648 through 28672. -/
private theorem abs_bound_2457627648_28672 :
    let p := refinedAbsBlock 27648 (refinedSplineSample 27648) 1024
    p.1 ≤ 75435185066287 ∧ p.2.1 ≤ 1129596867166205280 := by
  exact
    refined_abs_bounds_join (i := 27648) (m := 512) (j := 28160) (n := 512) (l := 1024) (v₁ :=
      38310574078572) (s₁ := 545528738944521904) (v₂ := 37124610987715) (s₂ := 584068128221683376)
      (by decide) (by decide) (by decide) (by decide) check27648 check28160

/-- Combine the checked bounds for grid indices 26624 through 28672. -/
private theorem abs_bound_2457626624_28672 :
    let p := refinedAbsBlock 26624 (refinedSplineSample 26624) 2048
    p.1 ≤ 156156280380002 ∧ p.2.1 ≤ 2099815666965518537 := by
  exact
    refined_abs_bounds_join (i := 26624) (m := 1024) (j := 27648) (n := 1024) (l := 2048) (v₁ :=
      80721095313715) (s₁ := 970218799799313257) (v₂ := 75435185066287) (s₂ := 1129596867166205280)
      (by decide) (by decide) (by decide) (by decide) abs_bound_2457626624_27648
      abs_bound_2457627648_28672

/-- Combine the checked bounds for grid indices 24576 through 28672. -/
private theorem abs_bound_2457624576_28672 :
    let p := refinedAbsBlock 24576 (refinedSplineSample 24576) 4096
    p.1 ≤ 334459920176038 ∧ p.2.1 ≤ 3514899255682798381 := by
  exact
    refined_abs_bounds_join (i := 24576) (m := 2048) (j := 26624) (n := 2048) (l := 4096) (v₁ :=
      178303639796036) (s₁ := 1415083588717279844) (v₂ := 156156280380002) (s₂ :=
      2099815666965518537) (by decide) (by decide) (by decide) (by decide)
      abs_bound_2457624576_26624 abs_bound_2457626624_28672

/-- Combine the checked bounds for grid indices 28672 through 29696. -/
private theorem abs_bound_2457628672_29696 :
    let p := refinedAbsBlock 28672 (refinedSplineSample 28672) 1024
    p.1 ≤ 70850856169551 ∧ p.2.1 ≤ 1279081576638028379 := by
  exact
    refined_abs_bounds_join (i := 28672) (m := 512) (j := 29184) (n := 512) (l := 1024) (v₁ :=
      36001212521418) (s₁ := 621436344232283719) (v₂ := 34849643648133) (s₂ := 657645232405744660)
      (by decide) (by decide) (by decide) (by decide) check28672 check29184

/-- Combine the checked bounds for grid indices 29696 through 30720. -/
private theorem abs_bound_2457629696_30720 :
    let p := refinedAbsBlock 29696 (refinedSplineSample 29696) 1024
    p.1 ≤ 65815165767977 ∧ p.2.1 ≤ 1418867213029146792 := by
  exact
    refined_abs_bounds_join (i := 29696) (m := 512) (j := 30208) (n := 512) (l := 1024) (v₁ :=
      33599333288466) (s₁ := 692622713340379728) (v₂ := 32215832479511) (s₂ := 726244499688767064)
      (by decide) (by decide) (by decide) (by decide) check29696 check30208

/-- Combine the checked bounds for grid indices 28672 through 30720. -/
private theorem abs_bound_2457628672_30720 :
    let p := refinedAbsBlock 28672 (refinedSplineSample 28672) 2048
    p.1 ≤ 136666021937528 ∧ p.2.1 ≤ 2697948789667175171 := by
  exact
    refined_abs_bounds_join (i := 28672) (m := 1024) (j := 29696) (n := 1024) (l := 2048) (v₁ :=
      70850856169551) (s₁ := 1279081576638028379) (v₂ := 65815165767977) (s₂ := 1418867213029146792)
      (by decide) (by decide) (by decide) (by decide) abs_bound_2457628672_29696
      abs_bound_2457629696_30720

/-- Combine the checked bounds for grid indices 30720 through 31744. -/
private theorem abs_bound_2457630720_31744 :
    let p := refinedAbsBlock 30720 (refinedSplineSample 30720) 1024
    p.1 ≤ 59823247140797 ∧ p.2.1 ≤ 1547284806445883423 := by
  exact
    refined_abs_bounds_join (i := 30720) (m := 512) (j := 31232) (n := 512) (l := 1024) (v₁ :=
      30707680895390) (s₁ := 758375181592906036) (v₂ := 29115566245407) (s₂ := 788909624852977387)
      (by decide) (by decide) (by decide) (by decide) check30720 check31232

/-- Combine the checked bounds for grid indices 31744 through 32768. -/
private theorem abs_bound_2457631744_32768 :
    let p := refinedAbsBlock 31744 (refinedSplineSample 31744) 1024
    p.1 ≤ 53276711810080 ∧ p.2.1 ≤ 1662743238980973595 := by
  exact
    refined_abs_bounds_join (i := 31744) (m := 512) (j := 32256) (n := 512) (l := 1024) (v₁ :=
      27475390766552) (s₁ := 817783820389372451) (v₂ := 25801321043528) (s₂ := 844959418591601144)
      (by decide) (by decide) (by decide) (by decide) check31744 check32256

/-- Combine the checked bounds for grid indices 30720 through 32768. -/
private theorem abs_bound_2457630720_32768 :
    let p := refinedAbsBlock 30720 (refinedSplineSample 30720) 2048
    p.1 ≤ 113099958950877 ∧ p.2.1 ≤ 3210028045426857018 := by
  exact
    refined_abs_bounds_join (i := 30720) (m := 1024) (j := 31744) (n := 1024) (l := 2048) (v₁ :=
      59823247140797) (s₁ := 1547284806445883423) (v₂ := 53276711810080) (s₂ := 1662743238980973595)
      (by decide) (by decide) (by decide) (by decide) abs_bound_2457630720_31744
      abs_bound_2457631744_32768

/-- Combine the checked bounds for grid indices 28672 through 32768. -/
private theorem abs_bound_2457628672_32768 :
    let p := refinedAbsBlock 28672 (refinedSplineSample 28672) 4096
    p.1 ≤ 249765980888405 ∧ p.2.1 ≤ 5907976835094032189 := by
  exact
    refined_abs_bounds_join (i := 28672) (m := 2048) (j := 30720) (n := 2048) (l := 4096) (v₁ :=
      136666021937528) (s₁ := 2697948789667175171) (v₂ := 113099958950877) (s₂ :=
      3210028045426857018) (by decide) (by decide) (by decide) (by decide)
      abs_bound_2457628672_30720 abs_bound_2457630720_32768

/-- Combine the checked bounds for grid indices 24576 through 32768. -/
public theorem abs_bound_24576 :
    let p := refinedAbsBlock 24576 (refinedSplineSample 24576) 8192
    p.1 ≤ 584225901064443 ∧ p.2.1 ≤ 9422876090776830570 := by
  exact
    refined_abs_bounds_join (i := 24576) (m := 4096) (j := 28672) (n := 4096) (l := 8192) (v₁ :=
      334459920176038) (s₁ := 3514899255682798381) (v₂ := 249765980888405) (s₂ :=
      5907976835094032189) (by decide) (by decide) (by decide) (by decide)
      abs_bound_2457624576_28672 abs_bound_2457628672_32768

end PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert
