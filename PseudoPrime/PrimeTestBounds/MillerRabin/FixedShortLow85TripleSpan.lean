/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow85TripleSteps

/-! # Row 85 from log height 540.36659 through 559.15669 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 540.36659
through 559.15669. Check each rational endpoint and join the closed cells. -/
theorem low_85_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 540.36659 559.15669 := by
  have p :=
    RowBudget.triple (low_85_budget_3 hrh) low_85_triple_72053 (54036659 / 100000)
      (54134263 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_72313 (54134263 / 100000)
        (27118629 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_72617 (27118629 / 50000)
        (54327471 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_72869 (54327471 / 100000)
        (27208651 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_73121 (27208651 / 50000)
        (27263543 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_73421 (27263543 / 50000)
        (2184643 / 4000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_73673 (2184643 / 4000)
        (54708699 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_73907 (54708699 / 100000)
        (54792937 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_74167 (54792937 / 100000)
        (10976159 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_74419 (10976159 / 20000)
        (54980237 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_74699 (54980237 / 100000)
        (13766843 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_74941 (13766843 / 25000)
        (55177783 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_75253 (55177783 / 100000)
        (2763597 / 5000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_75521 (2763597 / 5000)
        (55357889 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_75767 (55357889 / 100000)
        (13864761 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_76039 (13864761 / 25000)
        (27775997 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_76303 (27775997 / 50000)
        (27818407 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_76561 (27818407 / 50000)
        (3482579 / 6250) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_76801 (3482579 / 6250)
        (11158783 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_77003 (11158783 / 20000)
        (55858693 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_85_budget_3 hrh) low_85_triple_77191 (55858693 / 100000)
        (55915669 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
