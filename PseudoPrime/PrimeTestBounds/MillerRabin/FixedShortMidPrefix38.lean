/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow38
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow38
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights

/-! # Covered prefixes for MidRow38 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For row 38, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_38_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (326211302556790470679083775617631602689715221550 : ℤ) -
              3 * (32 * midRow38.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow38.W * 10 ^ 20) ≤
      signedPairMass midRow38.test X 179872 := by
  apply mid_row_38_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 39, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_39_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (457370639415468260881761033897923511744860536326 : ℤ) -
              3 * (32 * midRow39.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow39.W * 10 ^ 20) ≤
      signedPairMass midRow39.test X 179872 := by
  apply mid_row_39_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 40, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_40_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (445205921808450940265685805459828587344987417676 : ℤ) -
              3 * (32 * midRow40.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow40.W * 10 ^ 20) ≤
      signedPairMass midRow40.test X 179872 := by
  apply mid_row_40_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 41, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_41_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (433166773839016326634795159807663645250400412064 : ℤ) -
              3 * (32 * midRow41.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow41.W * 10 ^ 20) ≤
      signedPairMass midRow41.test X 179872 := by
  apply mid_row_41_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 48, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_48_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (986501252602850577576215733635071188592683872816 : ℤ) -
              3 * (32 * midRow48.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow48.W * 10 ^ 20) ≤
      signedPairMass midRow48.test X 179872 := by
  apply mid_row_48_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 49, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_49_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (344905933375745825507279671864920139481573661224 : ℤ) -
              3 * (32 * midRow49.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow49.W * 10 ^ 20) ≤
      signedPairMass midRow49.test X 179872 := by
  apply mid_row_49_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 50, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_50_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (334933047747955456013513687819728346582397214736 : ℤ) -
              3 * (32 * midRow50.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow50.W * 10 ^ 20) ≤
      signedPairMass midRow50.test X 179872 := by
  apply mid_row_50_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 51, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_51_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (903479470328511697812305804757920952546677532561 : ℤ) -
              3 * (32 * midRow51.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow51.W * 10 ^ 20) ≤
      signedPairMass midRow51.test X 179872 := by
  apply mid_row_51_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 52, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_52_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (877118297047719619082131233409778662595025481097 : ℤ) -
              3 * (32 * midRow52.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow52.W * 10 ^ 20) ≤
      signedPairMass midRow52.test X 179872 := by
  apply mid_row_52_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
