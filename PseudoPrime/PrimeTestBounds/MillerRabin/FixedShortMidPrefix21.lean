/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow21
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow21
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights

/-! # Covered prefixes for MidRow21 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For row 21, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_21_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (476518876680377900459910370276997151420189873015 : ℤ) -
              3 * (32 * midRow21.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow21.W * 10 ^ 20) ≤
      signedPairMass midRow21.test X 179872 := by
  apply mid_row_21_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 22, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_22_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (468452859354666761925027842532617971659512988588 : ℤ) -
              3 * (32 * midRow22.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow22.W * 10 ^ 20) ≤
      signedPairMass midRow22.test X 179872 := by
  apply mid_row_22_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 23, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_23_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (460312052705485786854320921605726749340709448762 : ℤ) -
              3 * (32 * midRow23.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow23.W * 10 ^ 20) ≤
      signedPairMass midRow23.test X 179872 := by
  apply mid_row_23_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 24, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_24_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (451905628152751832948749528669423605059336854696 : ℤ) -
              3 * (32 * midRow24.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow24.W * 10 ^ 20) ≤
      signedPairMass midRow24.test X 179872 := by
  apply mid_row_24_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 25, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_25_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (443255064200405483148418418348155164015723165689 : ℤ) -
              3 * (32 * midRow25.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow25.W * 10 ^ 20) ≤
      signedPairMass midRow25.test X 179872 := by
  apply mid_row_25_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 26, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_26_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (434443720394820218278010959279735950874468328832 : ℤ) -
              3 * (32 * midRow26.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow26.W * 10 ^ 20) ≤
      signedPairMass midRow26.test X 179872 := by
  apply mid_row_26_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
