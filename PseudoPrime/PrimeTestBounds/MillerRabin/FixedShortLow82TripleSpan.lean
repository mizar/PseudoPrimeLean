/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow82TripleSteps

/-! # Row 82 from log height 359.36862 through 374.76577 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 359.36862
through 374.76577. Check each rational endpoint and join the closed cells. -/
theorem low_82_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 359.36862 374.76577 := by
  have p :=
    RowBudget.triple (low_82_budget_3 hrh) low_82_triple_30689 (17968431 / 50000) (8998427 / 25000)
      6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_30781 (8998427 / 25000)
        (18023213 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_30893 (18023213 / 50000)
        (4515281 / 12500) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_31019 (4515281 / 12500)
        (18090157 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_31123 (18090157 / 50000)
        (9059533 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_31237 (9059533 / 25000) (1815937 / 5000)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_31387 (1815937 / 5000)
        (18205219 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_31547 (18205219 / 50000)
        (18245063 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_31699 (18245063 / 50000)
        (3656371 / 10000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_31817 (3656371 / 10000)
        (36625677 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_31907 (36625677 / 100000)
        (36664941 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_32009 (36664941 / 100000)
        (18352021 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_32089 (18352021 / 50000)
        (36759737 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_32191 (36759737 / 100000)
        (36815241 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_32297 (36815241 / 100000)
        (3685949 / 10000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_32377 (3685949 / 10000) (1154098 / 3125)
        6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_32507 (1154098 / 3125)
        (18503989 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_32653 (18503989 / 50000)
        (37095341 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_32803 (37095341 / 100000)
        (37171321 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_32957 (37171321 / 100000)
        (37241499 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_33091 (37241499 / 100000)
        (9331861 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_33247 (9331861 / 25000)
        (37402233 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_82_budget_3 hrh) low_82_triple_33391 (37402233 / 100000)
        (37476577 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
