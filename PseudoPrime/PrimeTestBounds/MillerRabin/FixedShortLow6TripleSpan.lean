/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow6TripleSteps

/-! # Row 6 from log height 559.15669 through 586.15146 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 559.15669
through 586.15146. Check each rational endpoint and join the closed cells. -/
theorem low_6_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 559.15669 586.15146 := by
  have p :=
    RowBudget.triple (low_6_budget_3 hrh) low_6_triple_77359 (55915669 / 100000) (5598813 / 10000) 7
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_77569 (5598813 / 10000) (28038571 / 50000)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_77813 (28038571 / 50000)
        (56181991 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_78121 (56181991 / 100000)
        (7033791 / 12500) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_78367 (7033791 / 12500)
        (56362303 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_78649 (56362303 / 100000)
        (28226933 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_78901 (28226933 / 50000) (1767033 / 3125)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_79181 (1767033 / 3125) (2264961 / 4000) 7
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_79411 (2264961 / 4000) (56714503 / 100000)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_79669 (56714503 / 100000)
        (7100089 / 12500) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_79907 (7100089 / 12500) (28447199 / 50000)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_80191 (28447199 / 50000) (2279353 / 4000)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_80449 (2279353 / 4000) (28536459 / 50000)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_80713 (28536459 / 50000)
        (57169329 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_81001 (57169329 / 100000)
        (57269211 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_81299 (57269211 / 100000) (1793249 / 3125)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_81637 (1793249 / 3125) (28745261 / 50000)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_81953 (28745261 / 50000)
        (28802063 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_82279 (28802063 / 50000)
        (57728473 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_82657 (57728473 / 100000)
        (57855873 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_83023 (57855873 / 100000)
        (14490057 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_83341 (14490057 / 25000)
        (29030167 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_83641 (29030167 / 50000)
        (14540917 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_83939 (14540917 / 25000)
        (11649631 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_84199 (11649631 / 20000)
        (58324967 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_84437 (58324967 / 100000)
        (29202577 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_84673 (29202577 / 50000)
        (14620361 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_84871 (14620361 / 25000) (3659163 / 6250)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_6_budget_3 hrh) low_6_triple_85103 (3659163 / 6250) (29307573 / 50000)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
