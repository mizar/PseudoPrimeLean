/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFourierAbsCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert.CubicAbs00000
import PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert.CubicAbs08192
import PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert.CubicAbs16384
import PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert.CubicAbs24576
import PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert.CubicAbs32768
import PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert.CubicAbs40960
import PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert.CubicAbs49152
import PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert.CubicAbs57344
import PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert.CubicAbs65536

/-! # Assemble the absolute height and variation bounds through the bridge -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert

/-- Combine the checked bounds for grid indices 0 through 16384. -/
private theorem abs_prefix_bounds0_16384 :
    let p := refinedAbsBlock 0 (refinedSplineSample 0) 16384
    p.1 ≤ 3511956092681 ∧ p.2.1 ≤ 6227274792204330 := by
  exact
    refined_abs_bounds_join (i := 0) (m := 8192) (j := 8192) (n := 8192) (l := 16384) (v₁ :=
      57565634032) (s₁ := 43701611881570) (v₂ := 3454390458649) (s₂ := 6183573180322760) (by decide)
      (by decide) (by decide) (by decide) abs_bound_0 abs_bound_8192

/-- Combine the checked bounds for grid indices 16384 through 32768. -/
private theorem abs_prefix_bounds16384_32768 :
    let p := refinedAbsBlock 16384 (refinedSplineSample 16384) 16384
    p.1 ≤ 864464131942117 ∧ p.2.1 ≤ 10303907894349098437 := by
  exact
    refined_abs_bounds_join (i := 16384) (m := 8192) (j := 24576) (n := 8192) (l := 16384) (v₁ :=
      280238230877674) (s₁ := 881031803572267867) (v₂ := 584225901064443) (s₂ :=
      9422876090776830570) (by decide) (by decide) (by decide) (by decide) abs_bound_16384
      abs_bound_24576

/-- Combine the checked bounds for grid indices 0 through 32768. -/
private theorem abs_prefix_bounds0_32768 :
    let p := refinedAbsBlock 0 (refinedSplineSample 0) 32768
    p.1 ≤ 867976088034798 ∧ p.2.1 ≤ 10310135169141302767 := by
  exact
    refined_abs_bounds_join (i := 0) (m := 16384) (j := 16384) (n := 16384) (l := 32768) (v₁ :=
      3511956092681) (s₁ := 6227274792204330) (v₂ := 864464131942117) (s₂ := 10303907894349098437)
      (by decide) (by decide) (by decide) (by decide) abs_prefix_bounds0_16384
      abs_prefix_bounds16384_32768

/-- Combine the checked bounds for grid indices 32768 through 49152. -/
private theorem abs_prefix_bounds32768_49152 :
    let p := refinedAbsBlock 32768 (refinedSplineSample 32768) 16384
    p.1 ≤ 451244834450486 ∧ p.2.1 ≤ 29850600817530728078 := by
  exact
    refined_abs_bounds_join (i := 32768) (m := 8192) (j := 40960) (n := 8192) (l := 16384) (v₁ :=
      174720232196092) (s₁ := 15662326434565697873) (v₂ := 276524602254394) (s₂ :=
      14188274382965030205) (by decide) (by decide) (by decide) (by decide) abs_bound_32768
      abs_bound_40960

/-- Combine the checked bounds for grid indices 57344 through 66561. -/
private theorem abs_prefix_bounds57344_66561 :
    let p := refinedAbsBlock 57344 (refinedSplineSample 57344) 9217
    p.1 ≤ 173186381647262 ∧ p.2.1 ≤ 7104633348361457726 := by
  exact
    refined_abs_bounds_join (i := 57344) (m := 8192) (j := 65536) (n := 1025) (l := 9217) (v₁ :=
      157547717798937) (s₁ := 6463121988694291944) (v₂ := 15638663848325) (s₂ := 641511359667165782)
      (by decide) (by decide) (by decide) (by decide) abs_bound_57344 abs_bound_65536

/-- Combine the checked bounds for grid indices 49152 through 66561. -/
private theorem abs_prefix_bounds49152_66561 :
    let p := refinedAbsBlock 49152 (refinedSplineSample 49152) 17409
    p.1 ≤ 407729352613645 ∧ p.2.1 ≤ 16745032030712729042 := by
  exact
    refined_abs_bounds_join (i := 49152) (m := 8192) (j := 57344) (n := 9217) (l := 17409) (v₁ :=
      234542970966383) (s₁ := 9640398682351271316) (v₂ := 173186381647262) (s₂ :=
      7104633348361457726) (by decide) (by decide) (by decide) (by decide) abs_bound_49152
      abs_prefix_bounds57344_66561

/-- Combine the checked bounds for grid indices 32768 through 66561. -/
private theorem abs_prefix_bounds32768_66561 :
    let p := refinedAbsBlock 32768 (refinedSplineSample 32768) 33793
    p.1 ≤ 858974187064131 ∧ p.2.1 ≤ 46595632848243457120 := by
  exact
    refined_abs_bounds_join (i := 32768) (m := 16384) (j := 49152) (n := 17409) (l := 33793) (v₁ :=
      451244834450486) (s₁ := 29850600817530728078) (v₂ := 407729352613645) (s₂ :=
      16745032030712729042) (by decide) (by decide) (by decide) (by decide)
      abs_prefix_bounds32768_49152 abs_prefix_bounds49152_66561

/-- Combine the checked bounds for grid indices 0 through 66561. -/
public theorem abs_prefix_bounds :
    let p := refinedAbsBlock 0 (refinedSplineSample 0) 66561
    p.1 ≤ 1726950275098929 ∧ p.2.1 ≤ 56905768017384759887 := by
  exact
    refined_abs_bounds_join (i := 0) (m := 32768) (j := 32768) (n := 33793) (l := 66561) (v₁ :=
      867976088034798) (s₁ := 10310135169141302767) (v₂ := 858974187064131) (s₂ :=
      46595632848243457120) (by decide) (by decide) (by decide) (by decide) abs_prefix_bounds0_32768
      abs_prefix_bounds32768_66561

end PseudoPrime.PrimeTestBounds.MillerRabin.VariationCert
