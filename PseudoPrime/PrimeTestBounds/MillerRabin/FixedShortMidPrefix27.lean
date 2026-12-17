/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow27
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow27
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights

/-! # Covered prefixes for MidRow27 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For row 27, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_27_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (425446647388091104658824227654147632706533053482 : ℤ) -
              3 * (32 * midRow27.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow27.W * 10 ^ 20) ≤
      signedPairMass midRow27.test X 179872 := by
  apply mid_row_27_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 28, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_28_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (416447423994489287418114094140107929232103582433 : ℤ) -
              3 * (32 * midRow28.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow28.W * 10 ^ 20) ≤
      signedPairMass midRow28.test X 179872 := by
  apply mid_row_28_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 29, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_29_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (407336218016394422370492778600705642608457627993 : ℤ) -
              3 * (32 * midRow29.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow29.W * 10 ^ 20) ≤
      signedPairMass midRow29.test X 179872 := by
  apply mid_row_29_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 30, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_30_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (398181615861252224950997555321033387118942178202 : ℤ) -
              3 * (32 * midRow30.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow30.W * 10 ^ 20) ≤
      signedPairMass midRow30.test X 179872 := by
  apply mid_row_30_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 31, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_31_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (389029131911560411071222286069791808970889919804 : ℤ) -
              3 * (32 * midRow31.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow31.W * 10 ^ 20) ≤
      signedPairMass midRow31.test X 179872 := by
  apply mid_row_31_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 32, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_32_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (379902650584237889107560746924932533076805107069 : ℤ) -
              3 * (32 * midRow32.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow32.W * 10 ^ 20) ≤
      signedPairMass midRow32.test X 179872 := by
  apply mid_row_32_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
