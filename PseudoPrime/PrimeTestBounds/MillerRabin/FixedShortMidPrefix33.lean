/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow33
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow33
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights

/-! # Covered prefixes for MidRow33 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For row 33, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_33_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (370781616555819394359210966744331619486604513170 : ℤ) -
              3 * (32 * midRow33.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow33.W * 10 ^ 20) ≤
      signedPairMass midRow33.test X 179872 := by
  apply mid_row_33_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 34, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_34_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (361717481683238733710985595954467035277680130409 : ℤ) -
              3 * (32 * midRow34.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow34.W * 10 ^ 20) ≤
      signedPairMass midRow34.test X 179872 := by
  apply mid_row_34_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 35, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_35_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (126973613759009544868343819415596269975974330205 : ℤ) -
              3 * (32 * midRow35.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow35.W * 10 ^ 20) ≤
      signedPairMass midRow35.test X 179872 := by
  apply mid_row_35_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 36, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_36_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (343725113159897906304430600999087382172108568464 : ℤ) -
              3 * (32 * midRow36.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow36.W * 10 ^ 20) ≤
      signedPairMass midRow36.test X 179872 := by
  apply mid_row_36_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 37, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_37_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (120569990542646464649357178314571590902908585095 : ℤ) -
              3 * (32 * midRow37.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow37.W * 10 ^ 20) ≤
      signedPairMass midRow37.test X 179872 := by
  apply mid_row_37_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
