/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow75TripleSteps

/-! # Row 75 from log height 440.76354 through 459.16719 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 440.76354
through 459.16719. Check each rational endpoint and join the closed cells. -/
theorem low_75_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 440.76354 459.16719 := by
  have p :=
    RowBudget.triple (low_75_budget_3 hrh) low_75_triple_47123 (22038177 / 50000) (1379352 / 3125) 6
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_47251 (1379352 / 3125)
        (11048323 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_47387 (11048323 / 25000)
        (11065451 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_47533 (11065451 / 25000)
        (22167469 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_47701 (22167469 / 50000)
        (11103161 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_47869 (11103161 / 25000)
        (44494873 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_48049 (44494873 / 100000)
        (44571921 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_48239 (44571921 / 100000)
        (44643813 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_48397 (44643813 / 100000)
        (22352927 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_48541 (22352927 / 50000)
        (22393331 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_48679 (22393331 / 50000)
        (11212057 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_48859 (11212057 / 25000)
        (8985681 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_49043 (8985681 / 20000)
        (22504117 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_49223 (22504117 / 50000)
        (11274263 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_49433 (11274263 / 25000)
        (2824089 / 6250) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_49639 (2824089 / 6250)
        (45273373 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_49831 (45273373 / 100000)
        (5670109 / 12500) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_50033 (5670109 / 12500)
        (11360843 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_50231 (11360843 / 25000)
        (22769587 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_50441 (22769587 / 50000)
        (45625389 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_50651 (45625389 / 100000)
        (22853321 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_50839 (22853321 / 50000)
        (45765031 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_50971 (45765031 / 100000)
        (11455801 / 25000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_51109 (11455801 / 25000)
        (4586781 / 10000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_75_budget_3 hrh) low_75_triple_51217 (4586781 / 10000)
        (45916719 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
