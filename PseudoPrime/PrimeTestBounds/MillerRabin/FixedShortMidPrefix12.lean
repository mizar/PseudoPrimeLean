/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights

/-! # Covered prefixes for MidRow12 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For row 12, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_12_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (755812657857531920260572382414721089970383056192 : ℤ) -
              3 * (32 * midRow12.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow12.W * 10 ^ 20) ≤
      signedPairMass midRow12.test X 179872 := by
  apply mid_row_12_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 13, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_13_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (752074847030732343160770060147942238900709744214 : ℤ) -
              3 * (32 * midRow13.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow13.W * 10 ^ 20) ≤
      signedPairMass midRow13.test X 179872 := by
  apply mid_row_13_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 14, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_14_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (2073909714492396613924909770346326566345684044637 : ℤ) -
              3 * (32 * midRow14.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow14.W * 10 ^ 20) ≤
      signedPairMass midRow14.test X 179872 := by
  apply mid_row_14_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 15, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_15_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (2057254192452136157928262497041128859482500498953 : ℤ) -
              3 * (32 * midRow15.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow15.W * 10 ^ 20) ≤
      signedPairMass midRow15.test X 179872 := by
  apply mid_row_15_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 16, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_16_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (2037809083571024735742097046308633765076593299469 : ℤ) -
              3 * (32 * midRow16.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow16.W * 10 ^ 20) ≤
      signedPairMass midRow16.test X 179872 := by
  apply mid_row_16_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 17, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_17_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (2016571036694843199025119469204575064653979134487 : ℤ) -
              3 * (32 * midRow17.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow17.W * 10 ^ 20) ≤
      signedPairMass midRow17.test X 179872 := by
  apply mid_row_17_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 18, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_18_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (1990643747931759319642576821993360657032776996466 : ℤ) -
              3 * (32 * midRow18.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow18.W * 10 ^ 20) ≤
      signedPairMass midRow18.test X 179872 := by
  apply mid_row_18_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 19, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_19_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (491061397787009529533558270021440181909947224623 : ℤ) -
              3 * (32 * midRow19.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow19.W * 10 ^ 20) ≤
      signedPairMass midRow19.test X 179872 := by
  apply mid_row_19_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 20, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_20_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (484211892214039320973011669224433937436981975011 : ℤ) -
              3 * (32 * midRow20.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow20.W * 10 ^ 20) ≤
      signedPairMass midRow20.test X 179872 := by
  apply mid_row_20_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
