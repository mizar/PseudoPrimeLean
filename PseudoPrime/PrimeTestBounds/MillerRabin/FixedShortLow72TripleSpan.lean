/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow72TripleSteps

/-! # Row 72 from log height 347.47941 through 359.36862 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 347.47941
through 359.36862. Check each rational endpoint and join the closed cells. -/
theorem low_72_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 347.47941 359.36862 := by
  have p :=
    RowBudget.triple (low_72_budget_3 hrh) low_72_triple_28591 (34747941 / 100000) (8705829 / 25000)
      6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_72_budget_3 hrh) low_72_triple_28723 (8705829 / 25000)
        (17466619 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_72_budget_3 hrh) low_72_triple_28909 (17466619 / 50000)
        (35042423 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_72_budget_3 hrh) low_72_triple_29101 (35042423 / 100000)
        (7027749 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_72_budget_3 hrh) low_72_triple_29269 (7027749 / 20000)
        (35246321 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_72_budget_3 hrh) low_72_triple_29453 (35246321 / 100000)
        (35364957 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_72_budget_3 hrh) low_72_triple_29671 (35364957 / 100000)
        (35476723 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_72_budget_3 hrh) low_72_triple_29873 (35476723 / 100000)
        (8892513 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_72_budget_3 hrh) low_72_triple_30029 (8892513 / 25000)
        (35639593 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_72_budget_3 hrh) low_72_triple_30161 (35639593 / 100000)
        (35720239 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_72_budget_3 hrh) low_72_triple_30307 (35720239 / 100000)
        (4475059 / 12500) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_72_budget_3 hrh) low_72_triple_30449 (4475059 / 12500)
        (35868857 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_72_budget_3 hrh) low_72_triple_30559 (35868857 / 100000)
        (17968431 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
