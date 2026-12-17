/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow88TripleSteps

/-! # Row 88 from log height 623.01999 through 645.606 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 623.01999
through 645.606. Check each rational endpoint and join the closed cells. -/
theorem low_88_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 623.01999 645.606 := by
  have p :=
    RowBudget.triple (low_88_budget_3 hrh) low_88_triple_96799 (62301999 / 100000)
      (62375961 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_97039 (62375961 / 100000) (312277 / 500)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_97283 (312277 / 500) (31259761 / 50000)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_97501 (31259761 / 50000)
        (7823403 / 12500) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_97711 (7823403 / 12500)
        (12530953 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_97931 (12530953 / 20000)
        (62725847 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_98143 (62725847 / 100000)
        (12557113 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_98347 (12557113 / 20000)
        (3927587 / 6250) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_98543 (3927587 / 6250) (3931997 / 6250)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_98773 (3931997 / 6250) (503829 / 800) 7
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_98981 (503829 / 800) (63059893 / 100000)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_99251 (63059893 / 100000)
        (63151987 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_99551 (63151987 / 100000)
        (31618209 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_99829 (31618209 / 50000)
        (3958449 / 6250) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_100153 (3958449 / 6250)
        (63426311 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_100447 (63426311 / 100000)
        (63517081 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_100747 (63517081 / 100000)
        (63611157 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_101051 (63611157 / 100000)
        (63694061 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_101323 (63694061 / 100000)
        (63787467 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_101627 (63787467 / 100000)
        (3993429 / 6250) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_101987 (3993429 / 6250)
        (16002239 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_102367 (16002239 / 25000)
        (12829483 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_102811 (12829483 / 20000)
        (3213729 / 5000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_103237 (3213729 / 5000) (4024189 / 6250)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_103619 (4024189 / 6250) (644919 / 1000)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_88_budget_3 hrh) low_88_triple_103969 (644919 / 1000) (322803 / 500) 7
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
