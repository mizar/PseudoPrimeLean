/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow65
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow65
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights

/-! # Covered prefixes for MidRow65 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For row 65, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_65_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (34462264267918184227389404420097966595682884259065 : ℤ) -
              3 * (32 * midRow65.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow65.W * 10 ^ 20) ≤
      signedPairMass midRow65.test X 179872 := by
  apply mid_row_65_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 66, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_66_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (12310495469036126649975787051379464050278729453724 : ℤ) -
              3 * (32 * midRow66.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow66.W * 10 ^ 20) ≤
      signedPairMass midRow66.test X 179872 := by
  apply mid_row_66_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 67, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_67_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (33932030683817259700841444455628576869486470366750 : ℤ) -
              3 * (32 * midRow67.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow67.W * 10 ^ 20) ≤
      signedPairMass midRow67.test X 179872 := by
  apply mid_row_67_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 68, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_68_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (33668015158426787890243468635618167441341457867616 : ℤ) -
              3 * (32 * midRow68.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow68.W * 10 ^ 20) ≤
      signedPairMass midRow68.test X 179872 := by
  apply mid_row_68_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 69, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_69_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (11900086338815716538568275812150740059909484534125 : ℤ) -
              3 * (32 * midRow69.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow69.W * 10 ^ 20) ≤
      signedPairMass midRow69.test X 179872 := by
  apply mid_row_69_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
