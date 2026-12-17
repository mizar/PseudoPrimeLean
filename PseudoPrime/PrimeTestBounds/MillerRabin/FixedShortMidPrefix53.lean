/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow53
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow53
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights

/-! # Covered prefixes for MidRow53 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For row 53, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_53_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (851448928266799343278512323464173316444711133254 : ℤ) -
              3 * (32 * midRow53.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow53.W * 10 ^ 20) ≤
      signedPairMass midRow53.test X 179872 := by
  apply mid_row_53_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 54, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_54_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (826413764932551787516544010399405688704445083343 : ℤ) -
              3 * (32 * midRow54.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow54.W * 10 ^ 20) ≤
      signedPairMass midRow54.test X 179872 := by
  apply mid_row_54_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 57, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_57_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (12664991680968410292136917392357774008148691382916 : ℤ) -
              3 * (32 * midRow57.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow57.W * 10 ^ 20) ≤
      signedPairMass midRow57.test X 179872 := by
  apply mid_row_57_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 58, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_58_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (12632628365393479017141816120851688681009355699204 : ℤ) -
              3 * (32 * midRow58.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow58.W * 10 ^ 20) ≤
      signedPairMass midRow58.test X 179872 := by
  apply mid_row_58_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 59, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_59_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (12600271429176160661849078127041371016179425969364 : ℤ) -
              3 * (32 * midRow59.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow59.W * 10 ^ 20) ≤
      signedPairMass midRow59.test X 179872 := by
  apply mid_row_59_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
