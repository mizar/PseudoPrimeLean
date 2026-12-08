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

/-- Check the partition between grid indices 65536 and 66048. -/
private theorem check65536 :
    let p := refinedAbsBlock 65536 (refinedSplineSample 65536) 512
    p.1 ≤ 7908973420289 ∧ p.2.1 ≤ 324455306139674094 := by
  exact
    refined_cubic_check_sound (i := 65536) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 1, 63, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 66048 and 66560. -/
private theorem check66048 :
    let p := refinedAbsBlock 66048 (refinedSplineSample 66048) 512
    p.1 ≤ 7714787894015 ∧ p.2.1 ≤ 316446645930920601 := by
  exact
    refined_cubic_check_sound (i := 66048) (parts := [1, 63, 64, 1, 63, 64, 1, 63, 64, 64, 64])
      (by decide +kernel)

/-- Check the partition between grid indices 66560 and 66561. -/
private theorem check66560 :
    let p := refinedAbsBlock 66560 (refinedSplineSample 66560) 1
    p.1 ≤ 14902534021 ∧ p.2.1 ≤ 609407596571087 := by
  exact refined_cubic_check_sound (i := 66560) (parts := [1]) (by decide +kernel)

/-- Combine the checked bounds for grid indices 66048 through 66561. -/
private theorem abs_bound_6553666048_66561 :
    let p := refinedAbsBlock 66048 (refinedSplineSample 66048) 513
    p.1 ≤ 7729690428036 ∧ p.2.1 ≤ 317056053527491688 := by
  exact
    refined_abs_bounds_join (i := 66048) (m := 512) (j := 66560) (n := 1) (l := 513) (v₁ :=
      7714787894015) (s₁ := 316446645930920601) (v₂ := 14902534021) (s₂ := 609407596571087)
      (by decide) (by decide) (by decide) (by decide) check66048 check66560

/-- Combine the checked bounds for grid indices 65536 through 66561. -/
public theorem abs_bound_65536 :
    let p := refinedAbsBlock 65536 (refinedSplineSample 65536) 1025
    p.1 ≤ 15638663848325 ∧ p.2.1 ≤ 641511359667165782 := by
  exact
    refined_abs_bounds_join (i := 65536) (m := 512) (j := 66048) (n := 513) (l := 1025) (v₁ :=
      7908973420289) (s₁ := 324455306139674094) (v₂ := 7729690428036) (s₂ := 317056053527491688)
      (by decide) (by decide) (by decide) (by decide) check65536 abs_bound_6553666048_66561

end PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert
