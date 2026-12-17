/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow78TripleSteps

/-! # Row 78 from log height 586.15146 through 623.01999 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 586.15146
through 623.01999. Check each rational endpoint and join the closed cells. -/
theorem low_78_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 586.15146 623.01999 := by
  have p :=
    RowBudget.triple (low_78_budget_3 hrh) low_78_triple_85313 (29307573 / 50000) (29342773 / 50000)
      7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_85523 (29342773 / 50000)
        (14689061 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_85733 (14689061 / 25000)
        (7354321 / 12500) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_85933 (7354321 / 12500)
        (58897043 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_86161 (58897043 / 100000)
        (58959319 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_86353 (58959319 / 100000)
        (14760211 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_86599 (14760211 / 25000)
        (2956687 / 5000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_86869 (2956687 / 5000)
        (29605423 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_87119 (29605423 / 50000)
        (29641921 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_87337 (29641921 / 50000)
        (3710267 / 6250) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_87587 (3710267 / 6250)
        (14863013 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_87853 (14863013 / 25000)
        (59550979 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_88129 (59550979 / 100000)
        (59638161 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_88427 (59638161 / 100000)
        (59709867 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_88643 (59709867 / 100000)
        (59758767 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_88793 (59758767 / 100000)
        (59807551 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_88937 (59807551 / 100000)
        (59871223 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_89137 (59871223 / 100000)
        (2997483 / 5000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_89387 (2997483 / 5000)
        (60020413 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_89603 (60020413 / 100000)
        (60105791 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_89867 (60105791 / 100000)
        (60190891 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_90127 (60190891 / 100000)
        (12058823 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_90439 (12058823 / 20000)
        (30198467 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_90749 (30198467 / 50000)
        (30244173 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_91033 (30244173 / 50000)
        (60572097 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_91309 (60572097 / 100000)
        (15166601 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_91591 (15166601 / 25000)
        (30378373 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_91873 (30378373 / 50000)
        (60832327 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_92119 (60832327 / 100000)
        (30452033 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_92357 (30452033 / 50000)
        (30491361 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_92593 (30491361 / 50000)
        (61068277 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_92867 (61068277 / 100000)
        (61178367 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_93199 (61178367 / 100000)
        (61277387 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_93529 (61277387 / 100000)
        (30693271 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_93871 (30693271 / 50000)
        (15365917 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_94121 (15365917 / 25000)
        (61557941 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_94421 (61557941 / 100000)
        (6163793 / 10000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_94651 (6163793 / 10000)
        (30860561 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_94933 (30860561 / 50000)
        (30900279 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_95191 (30900279 / 50000)
        (3867697 / 6250) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_95443 (3867697 / 6250)
        (30984451 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_95731 (30984451 / 50000)
        (62057757 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_96017 (62057757 / 100000)
        (62153073 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_96323 (62153073 / 100000)
        (7778881 / 12500) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_78_budget_3 hrh) low_78_triple_96557 (7778881 / 12500)
        (62301999 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
