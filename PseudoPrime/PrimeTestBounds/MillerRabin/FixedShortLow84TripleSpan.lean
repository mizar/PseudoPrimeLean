/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow84TripleSteps

/-! # Row 84 from log height 459.16719 through 486.04173 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The triple comparison holds on the entire interval from 459.16719
through 486.04173. Check each rational endpoint and join the closed cells. -/
theorem low_84_triple_span (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 459.16719 486.04173 := by
  have p :=
    RowBudget.triple (low_84_budget_3 hrh) low_84_triple_51329 (45916719 / 100000) (9191837 / 20000)
      6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_51431 (9191837 / 20000)
        (23008739 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_51563 (23008739 / 50000)
        (9218033 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_51721 (9218033 / 20000)
        (46172253 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_51929 (46172253 / 100000)
        (9252719 / 20000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_52127 (9252719 / 20000)
        (5793121 / 12500) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_52321 (5793121 / 12500)
        (46435501 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_52543 (46435501 / 100000)
        (23255679 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_52727 (23255679 / 50000)
        (23298167 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_52919 (23298167 / 50000)
        (46676239 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_53117 (46676239 / 100000)
        (23384913 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_53327 (23384913 / 50000)
        (23431497 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_53551 (23431497 / 50000)
        (46941803 / 100000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_53731 (46941803 / 100000)
        (23514743 / 50000) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_53959 (23514743 / 50000)
        (47130519 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_54193 (47130519 / 100000)
        (5902167 / 12500) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_54413 (5902167 / 12500)
        (11825919 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_54617 (11825919 / 25000)
        (47403237 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_54851 (47403237 / 100000)
        (47493317 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_55079 (47493317 / 100000) (380699 / 800)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_55291 (380699 / 800) (9532631 / 20000) 7
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_55487 (9532631 / 20000)
        (47734167 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_55663 (47734167 / 100000)
        (47804857 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_55837 (47804857 / 100000)
        (11973223 / 25000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_56041 (11973223 / 25000)
        (47976191 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_56249 (47976191 / 100000)
        (48059099 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_56453 (48059099 / 100000)
        (48132931 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_56633 (48132931 / 100000)
        (24109729 / 50000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_56843 (24109729 / 50000)
        (48309893 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_57073 (48309893 / 100000)
        (9681697 / 20000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_57301 (9681697 / 20000) (1516097 / 3125)
        7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (RowBudget.triple (low_84_budget_3 hrh) low_84_triple_57571 (1516097 / 3125)
        (48604173 / 100000) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
