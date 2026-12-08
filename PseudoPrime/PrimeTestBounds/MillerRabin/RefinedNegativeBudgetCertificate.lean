/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeBlock0
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeBlock8789
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeBlock16532
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeBlock27947

/-! # Certify the three totals on the entire negative parent range -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The exact curvature, jump, and mass numerators of parents `[0, 66559)`. -/
public theorem refined_negative_budget_certified :
    refinedNegBudgetSums 0 66559 =
      refinedNegDecode
        (31875487701159674977690302320929900, 471010711936435051038029830314264,
          465368468606961404911937456186284335171243195512) :=
  (refined_neg_budget_join (start := 0) (m := 16532) (n := 50027)
        (refined_neg_budget_join (start := 0) (m := 8789) (n := 7743) refined_negative_block_0
          refined_negative_block_8789)
        (refined_neg_budget_join (start := 16532) (m := 11415) (n := 38612)
          refined_negative_block_16532 refined_negative_block_27947)).trans
    (congrArg refinedNegDecode (by decide +kernel))

end PseudoPrime.PrimeTestBounds.MillerRabin
