/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow85SingleInitial

/-! # Row 85 from log height 602.70754 through 645.606 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The single comparison holds on the entire interval from 602.70754
through 645.606. Check each rational endpoint and join the closed cells. -/
theorem low_85_single_span (hrh : RiemannHypothesis) :
    MassSpan (SingleMassAbove 3) 602.70754 645.606 := by
  have p :=
    RowBudget.single (low_85_budget_1 hrh) low_85_single_90379 (30135377 / 50000) (322803 / 500) 7
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
