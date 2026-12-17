/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortProjected
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow06
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow06
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights

/-! # Covered prefixes for MidRow06 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For row 6, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_6_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (187477561095366440984848026333518644665576347569 : ℤ) -
              3 * (32 * midRow6.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow6.W * 10 ^ 20) ≤
      signedPairMass midRow6.test X 179872 := by
  apply mid_row_6_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 7, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_7_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (524134148904818824889992483874366083294441150898 : ℤ) -
              3 * (32 * midRow7.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow7.W * 10 ^ 20) ≤
      signedPairMass midRow7.test X 179872 := by
  apply mid_row_7_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 8, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_8_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (526353346941939650271872155477508133598023028256 : ℤ) -
              3 * (32 * midRow8.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow8.W * 10 ^ 20) ≤
      signedPairMass midRow8.test X 179872 := by
  apply mid_row_8_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 9, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_9_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (759548395117481162395141982591299230144988219065 : ℤ) -
              3 * (32 * midRow9.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow9.W * 10 ^ 20) ≤
      signedPairMass midRow9.test X 179872 := by
  apply mid_row_9_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 10, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_10_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (759797624807832154643208990014824020886327342772 : ℤ) -
              3 * (32 * midRow10.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow10.W * 10 ^ 20) ≤
      signedPairMass midRow10.test X 179872 := by
  apply mid_row_10_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

/-- For row 11, all direct prime powers have covered bases once X reaches
179871. The checked linear projection includes the rounding correction below. -/
theorem mid_11_prefix {X : ℝ} (hx : 179871 ≤ X) :
    ((3 * (758499233508861257351801710785094649055694148210 : ℤ) -
              3 * (32 * midRow11.W) * 16394915082 :
            ℤ) :
          ℝ) /
        (32 * midRow11.W * 10 ^ 20) ≤
      signedPairMass midRow11.test X 179872 := by
  apply mid_row_11_valid.linear_prefix (by decide +kernel) hx
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
