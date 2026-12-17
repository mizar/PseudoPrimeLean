/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow77TripleSteps

/-! # Row 77 from log height 516.56186 through 540.36659 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 516.56186
through 540.36659. Check each rational endpoint and join the closed cells. -/
theorem low_77_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 516.56186 540.36659 := by
  have p :=
    RowBudget.triple (low_77_budget_3 hrh) low_77_triple_65617 (25828093 / 50000)
      (51713319 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_65761 (51713319 / 100000)
        (10356799 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_65951 (10356799 / 20000)
        (51854457 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_66137 (51854457 / 100000)
        (2077163 / 4000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_66337 (2077163 / 4000)
        (25988599 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_66467 (25988599 / 50000)
        (26019129 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_66629 (26019129 / 50000)
        (26051749 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_66797 (26051749 / 50000)
        (26082103 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_66959 (26082103 / 50000)
        (52233379 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_67153 (52233379 / 100000)
        (52306643 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_67349 (52306643 / 100000)
        (13097067 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_67567 (13097067 / 25000)
        (26243341 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_67829 (26243341 / 50000)
        (10518639 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_68113 (10518639 / 20000)
        (10540689 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_68399 (10540689 / 20000)
        (13195903 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_68611 (13195903 / 25000)
        (26431711 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_68821 (26431711 / 50000)
        (10589421 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_69073 (10589421 / 20000)
        (53034617 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_69313 (53034617 / 100000)
        (26556731 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_69499 (26556731 / 50000)
        (26600129 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_69763 (26600129 / 50000)
        (53257873 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_69911 (53257873 / 100000)
        (10662243 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_70061 (10662243 / 20000)
        (53364413 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_70207 (53364413 / 100000)
        (10686759 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_70393 (10686759 / 20000)
        (6687873 / 12500) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_70589 (6687873 / 12500)
        (53575989 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_70783 (53575989 / 100000)
        (10727327 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_70957 (10727327 / 20000)
        (53709153 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_71153 (53709153 / 100000)
        (53781459 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_71353 (53781459 / 100000)
        (53865501 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_71569 (53865501 / 100000)
        (26978621 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_77_budget_3 hrh) low_77_triple_71837 (26978621 / 50000)
        (54036659 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
