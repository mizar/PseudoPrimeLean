/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThrough39
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow41TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow43TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow46TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow19TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow53TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow54TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow57TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow59TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow81TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow61TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow11TripleSpan

/-! # Signed triple comparisons through log height 255.45086 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The adjacent triple tests cover the entire interval from 111.2111
through 255.45086 under RH, including both endpoints of each comparison. -/
theorem fixedShort_span_to_11 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 111.2111 255.45086 := by
  have h := low_41_triple_span hrh
  have h := h.join (low_43_triple_span hrh)
  have h := h.join (low_46_triple_span hrh)
  have h := h.join (low_19_triple_span hrh)
  have h := h.join (low_53_triple_span hrh)
  have h := h.join (low_54_triple_span hrh)
  have h := h.join (low_57_triple_span hrh)
  have h := h.join (low_59_triple_span hrh)
  have h := h.join (low_81_triple_span hrh)
  have h := h.join (low_61_triple_span hrh)
  have h := h.join (low_11_triple_span hrh)
  exact h

/-- For odd n greater than one, the low triple test now starts at
255.45086. The band checks and the two higher comparisons are unchanged. -/
theorem fixedShort_criterion_after_11 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hs : ShortBandChecks)
    (low :
      255.45086 ≤ Real.log n →
        Real.log n ≤ 645.606 → SignedMassAbove (Real.log n) (fixedShortCutoff (Real.log n)))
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
  refine fixedShort_criterion_of_triples hn ho hg hs ?_ mid late
  intro hl hu
  rcases le_total (Real.log n) 255.45086 with h | h
  · exact fixedShort_span_to_11 hg.riemann _ hl h
  · exact low h hu

end PseudoPrime.PrimeTestBounds.MillerRabin
