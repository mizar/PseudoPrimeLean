/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow36Cells
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow39TripleSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSingleSpan
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTestCells

/-! # Residual bounds needed for the corrected Miller-Rabin criterion -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Pair the first post-band triple comparison with the single cover.
The latter extends well beyond the endpoint of row 39. -/
theorem fixedShort_through_39 (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hs : ShortBandChecks) : LowInterval 24.5 111.2111 := by
  apply (fixedShort_through_36 hg hs).join
  refine LowInterval.of_spans ?_ (low_39_triple_span hg.riemann)
  intro L hl hu
  exact fixedShort_single_span hg.riemann L hl (hu.trans (by norm_num only))

/-- The low single comparison is complete. For odd n greater than one,
GRH and the five spectral comparisons reduce the remaining work to
three triple comparisons at the actual log height of n. -/
theorem fixedShort_criterion_of_triples {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hs : ShortBandChecks)
    (low :
      111.2111 ≤ Real.log n →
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
  refine fixedShort_criterion_of_tests hn ho hg fixedShort_smooth ?_ mid late
  intro hl hu
  rcases le_total (Real.log n) 111.2111 with h | h
  · exact fixedShort_through_39 hg hs n hn ho hl h
  have h1 := fixedShort_single_span hg.riemann _ (le_trans (by norm_num only) h) hu
  exact Or.inl ⟨h1, low h hu⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
