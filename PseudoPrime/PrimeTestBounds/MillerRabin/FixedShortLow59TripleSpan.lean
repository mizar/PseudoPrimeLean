/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow59TripleSteps

/-! # Row 59 from log height 190.13933 through 204.69092 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 190.13933
through 204.69092. Check each rational endpoint and join the closed cells. -/
theorem low_59_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 190.13933 204.69092 := by
  have p :=
    RowBudget.triple (low_59_budget_3 hrh) low_59_triple_7853 (19013933 / 100000) (954181 / 5000) 5
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_7907 (954181 / 5000) (9578449 / 50000) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_7963 (9578449 / 50000) (4807403 / 25000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8039 (4807403 / 25000) (9640513 / 50000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8093 (9640513 / 50000) (9676199 / 50000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8161 (9676199 / 50000)
        (19413151 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8209 (19413151 / 100000)
        (19463387 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8263 (19463387 / 100000)
        (9766611 / 50000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8317 (9766611 / 50000) (9806209 / 50000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8389 (9806209 / 50000) (984051 / 5000) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8461 (984051 / 5000) (19748983 / 100000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8527 (19748983 / 100000)
        (19797077 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8573 (19797077 / 100000)
        (19844881 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8609 (19844881 / 100000)
        (4970723 / 25000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8647 (4970723 / 25000) (9965087 / 50000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8699 (9965087 / 50000)
        (19995947 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8761 (19995947 / 100000)
        (20079923 / 100000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8839 (20079923 / 100000)
        (2016303 / 10000) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8923 (2016303 / 10000) (161817 / 800) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_8971 (161817 / 800) (20290607 / 100000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_9043 (20290607 / 100000) (814501 / 4000)
        5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_9109 (814501 / 4000) (638001 / 3125) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_59_budget_3 hrh) low_59_triple_9161 (638001 / 3125) (5117273 / 25000) 5
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
