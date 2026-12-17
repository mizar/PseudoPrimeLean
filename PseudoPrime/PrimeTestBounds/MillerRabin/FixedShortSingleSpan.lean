/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow36SingleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow57SingleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow5SingleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow85SingleSpan

/-! # Complete single-character cover above the two bands -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Four rows suffice for the single comparison after height 102.90993.
Their thirty-one intervals use the corrected cutoff at each left endpoint. -/
theorem fixedShort_single_span (hrh : RiemannHypothesis) :
    MassSpan (SingleMassAbove 3) 102.90993 645.606 := by
  have h := (low_36_single_span hrh).join (low_57_single_span hrh)
  exact (h.join (low_5_single_span hrh)).join (low_85_single_span hrh)

end PseudoPrime.PrimeTestBounds.MillerRabin
