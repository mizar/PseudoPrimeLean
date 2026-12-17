/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow60
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow60
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights

/-! # Covered prefixes for MidRow60 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For row 60, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_60_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (12567920872316455226258703410926821013658902193396 : ℤ) -
              3 * (32 * midRow60.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow60.W * 10 ^ 20) ≤
      signedPairMass midRow60.test X 179872 := by
  apply mid_row_60_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 61, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_61_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (12535576694814362710370691972508038673447784371300 : ℤ) -
              3 * (32 * midRow61.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow61.W * 10 ^ 20) ≤
      signedPairMass midRow61.test X 179872 := by
  apply mid_row_61_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 62, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_62_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (12503238896669883114185043811785023995546072503076 : ℤ) -
              3 * (32 * midRow62.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow62.W * 10 ^ 20) ≤
      signedPairMass midRow62.test X 179872 := by
  apply mid_row_62_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 63, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_63_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (12470907477883016437701758928757776979953766588724 : ℤ) -
              3 * (32 * midRow63.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow63.W * 10 ^ 20) ≤
      signedPairMass midRow63.test X 179872 := by
  apply mid_row_63_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
