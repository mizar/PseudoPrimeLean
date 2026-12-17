/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThrough11
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow65TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow12TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow69TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow71TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow5TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow72TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow82TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow73TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow14TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow83TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow75TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow84TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow76TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow77TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow85TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow6TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow78TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow88TripleSpan

/-! # Completing the ordinary low triple comparisons -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under RH the remaining eighteen rows cover all log heights
from 255.45086 through 645.606 by matching adjacent closed intervals. -/
theorem fixedShort_last_triples (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 255.45086 645.606 := by
  have h := low_65_triple_span hrh
  have h := h.join (low_12_triple_span hrh)
  have h := h.join (low_69_triple_span hrh)
  have h := h.join (low_71_triple_span hrh)
  have h := h.join (low_5_triple_span hrh)
  have h := h.join (low_72_triple_span hrh)
  have h := h.join (low_82_triple_span hrh)
  have h := h.join (low_73_triple_span hrh)
  have h := h.join (low_14_triple_span hrh)
  have h := h.join (low_83_triple_span hrh)
  have h := h.join (low_75_triple_span hrh)
  have h := h.join (low_84_triple_span hrh)
  have h := h.join (low_76_triple_span hrh)
  have h := h.join (low_77_triple_span hrh)
  have h := h.join (low_85_triple_span hrh)
  have h := h.join (low_6_triple_span hrh)
  have h := h.join (low_78_triple_span hrh)
  have h := h.join (low_88_triple_span hrh)
  exact h

/-- For odd n greater than one, GRH, the five band checks and the two
higher signed mass comparisons suffice for the corrected witness criterion.
The last triple span discharges the remaining ordinary low comparisons. -/
theorem fixedShort_criterion_of_middle {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hs : ShortBandChecks)
    (mid :
      727.75 ≤ Real.log n →
        Real.log n ≤ 6000 → SignedMassAbove (Real.log n) (fixedShortCutoff (Real.log n)))
    (late :
      8000 ≤ Real.log n →
        Real.log n ≤ 11000 → SignedMassAbove (Real.log n) (fixedShortCutoff (Real.log n))) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact
    fixedShort_criterion_after_11 hn ho hg hs (fixedShort_last_triples hg.riemann (Real.log n)) mid
      late

end PseudoPrime.PrimeTestBounds.MillerRabin
