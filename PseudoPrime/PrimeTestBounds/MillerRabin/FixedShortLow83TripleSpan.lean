/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow83TripleSteps

/-! # Row 83 from log height 422.50735 through 440.76354 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 422.50735
through 440.76354. Check each rational endpoint and join the closed cells. -/
theorem low_83_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 422.50735 440.76354 := by
  have p :=
    RowBudget.triple (low_83_budget_3 hrh) low_83_triple_43117 (8450147 / 20000) (42370341 / 100000)
      6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_43331 (42370341 / 100000)
        (21229539 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_43577 (21229539 / 50000)
        (42547263 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_43759 (42547263 / 100000)
        (8528033 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_43969 (8528033 / 20000) (2136627 / 5000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_44159 (2136627 / 5000)
        (42839753 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_44389 (42839753 / 100000)
        (21475719 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_44641 (21475719 / 50000)
        (4306233 / 10000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_44879 (4306233 / 10000) (2158879 / 5000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_45137 (2158879 / 5000)
        (43292063 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_45377 (43292063 / 100000)
        (4340081 / 10000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_45613 (4340081 / 10000)
        (43499049 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_45841 (43499049 / 100000)
        (43601561 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_46061 (43601561 / 100000)
        (43684067 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_46237 (43684067 / 100000)
        (10941537 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_46411 (10941537 / 25000)
        (43833441 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_46573 (43833441 / 100000)
        (43909999 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_46751 (43909999 / 100000)
        (43995743 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_83_budget_3 hrh) low_83_triple_46933 (43995743 / 100000)
        (22038177 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
