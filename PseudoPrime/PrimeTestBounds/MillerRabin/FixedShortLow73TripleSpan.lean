/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow73TripleSteps

/-! # Row 73 from log height 374.76577 through 398.66391 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 374.76577
through 398.66391. Check each rational endpoint and join the closed cells. -/
theorem low_73_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 374.76577 398.66391 := by
  have p :=
    RowBudget.triple (low_73_budget_3 hrh) low_73_triple_33529 (37476577 / 100000)
      (37545969 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_33647 (37545969 / 100000)
        (3765063 / 10000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_33857 (3765063 / 10000)
        (37760441 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_34061 (37760441 / 100000)
        (37863797 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_34261 (37863797 / 100000)
        (18977483 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_34439 (18977483 / 50000)
        (7612529 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_34631 (7612529 / 20000)
        (9543811 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_34849 (9543811 / 25000)
        (3829823 / 10000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_35089 (3829823 / 10000)
        (9602283 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_35311 (9602283 / 25000)
        (38519243 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_35521 (38519243 / 100000)
        (9657137 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_35731 (9657137 / 25000)
        (38715441 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_35899 (38715441 / 100000)
        (19403539 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_36083 (19403539 / 50000)
        (38908899 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_36277 (38908899 / 100000)
        (38999421 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_36457 (38999421 / 100000)
        (39073543 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_36607 (39073543 / 100000)
        (19584147 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_36793 (19584147 / 50000)
        (39278163 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_37003 (39278163 / 100000)
        (1969367 / 5000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_37223 (1969367 / 5000) (7898119 / 20000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_37423 (7898119 / 20000)
        (39582859 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_37607 (39582859 / 100000)
        (4961863 / 12500) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_37831 (4961863 / 12500)
        (19890473 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_73_budget_3 hrh) low_73_triple_38011 (19890473 / 50000)
        (39866391 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
