/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThroughLate
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntrySpan0
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntrySpan1
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntrySpan2
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox179931
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcEarly
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortFixedBridge
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcUpper

/-! # The full middle range of the corrected witness criterion -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under RH the three initial rows and the corrected fixed cut
at 179931 reach the moving grid. The middle fixed bridge overlaps
the upper moving grid, so the two cases cover the stated closed range. -/
theorem fixedShort_middle (hrh : RiemannHypothesis) : MassSpan SignedMassAbove 727.75 6000 := by
  have h := (entry_span_0 hrh).join (entry_span_1 hrh)
  have h := h.join (entry_span_2 hrh)
  have h := h.join (box_179931 hrh)
  have h := h.join (fixedShort_arc_early hrh)
  have h := h.join (fixedShort_fixed_bridge hrh)
  intro L hl hu
  rcases le_total L 4264.93246 with hL | hL
  · exact h L hl hL
  exact
    fixedShort_arc_upper hrh L ((by norm_num only : (4264.6881 : ℝ) ≤ 4264.93246).trans hL)
      (hu.trans (by norm_num only))

/-- For odd n greater than one, GRH and the five exceptional spectral
comparisons suffice for the fixed-short prime criterion. The complete
middle and late comparisons supply all higher intervals. -/
theorem fixedShort_criterion_of_bands {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hs : ShortBandChecks) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact fixedShort_criterion_before_late hn ho hg hs (fixedShort_middle hg.riemann _)

end PseudoPrime.PrimeTestBounds.MillerRabin
