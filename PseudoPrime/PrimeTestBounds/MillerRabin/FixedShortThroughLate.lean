/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThroughOrdinary
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcLate

/-! # Discharging the last moving comparison -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, only the five low band tests and the middle comparison
remain. The last moving span contains the entire interval from 8000 to
11000, including both endpoints. -/
theorem fixedShort_criterion_before_late {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hs : ShortBandChecks)
    (mid :
      727.75 ≤ Real.log n →
        Real.log n ≤ 6000 → SignedMassAbove (Real.log n) (fixedShortCutoff (Real.log n))) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine fixedShort_criterion_of_middle hn ho hg hs mid ?_
  intro hl hu
  exact
    fixedShort_arc_late hg.riemann _ ((by norm_num only : (7999.435 : ℝ) ≤ 8000).trans hl)
      (hu.trans (by norm_num only))

end PseudoPrime.PrimeTestBounds.MillerRabin
