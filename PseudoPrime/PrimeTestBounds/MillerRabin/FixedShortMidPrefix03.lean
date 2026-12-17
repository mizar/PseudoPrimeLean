/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow03
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow03
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights

/-! # Covered prefixes for MidRow03 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For row 3, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_3_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (2019482571022362106673628692209454856237604057471 : ℤ) -
              3 * (32 * midRow3.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow3.W * 10 ^ 20) ≤
      signedPairMass midRow3.test X 179872 := by
  apply mid_row_3_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 4, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_4_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (736354016100686961849406995007391258973977670909 : ℤ) -
              3 * (32 * midRow4.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow4.W * 10 ^ 20) ≤
      signedPairMass midRow4.test X 179872 := by
  apply mid_row_4_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
