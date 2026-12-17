/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow70
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow70
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights

/-! # Covered prefixes for MidRow70 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For row 70, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_70_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (46355377722419431138000823274246603566928577682425 : ℤ) -
              3 * (32 * midRow70.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow70.W * 10 ^ 20) ≤
      signedPairMass midRow70.test X 179872 := by
  apply mid_row_70_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 71, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_71_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (45128149934810225603736245728805524351393546951250 : ℤ) -
              3 * (32 * midRow71.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow71.W * 10 ^ 20) ≤
      signedPairMass midRow71.test X 179872 := by
  apply mid_row_71_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 72, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_72_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (43917880761655676457035067328707503025558941709050 : ℤ) -
              3 * (32 * midRow72.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow72.W * 10 ^ 20) ≤
      signedPairMass midRow72.test X 179872 := by
  apply mid_row_72_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 73, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_73_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (42726347531674234133732639407459570967128345977025 : ℤ) -
              3 * (32 * midRow73.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow73.W * 10 ^ 20) ≤
      signedPairMass midRow73.test X 179872 := by
  apply mid_row_73_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 76, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_76_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (200493415108067300206852305702334562859917527841325 : ℤ) -
              3 * (32 * midRow76.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow76.W * 10 ^ 20) ≤
      signedPairMass midRow76.test X 179872 := by
  apply mid_row_76_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 77, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_77_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (203250610948852492259064420562565551830298143914275 : ℤ) -
              3 * (32 * midRow77.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow77.W * 10 ^ 20) ≤
      signedPairMass midRow77.test X 179872 := by
  apply mid_row_77_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
