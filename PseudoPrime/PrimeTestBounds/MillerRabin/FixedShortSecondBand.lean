/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortUniformCell
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandFourSecond
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandFourSecondTail
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneTail
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneE

/-! # Nonuniform tests in the second exceptional interval -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem single (hrh : RiemannHypothesis) : SingleMassAbove 4 89.892 1401 := by
  have h : lowRow1.LowBound 1 1286 ((89.892 + Real.log 4) / 2) := by
    apply low_one_bound_1 hrh
    rw [low_1_score_1286, show (4 : ℝ) = 2 ^ 2 by norm_num only, Real.log_pow]
    norm_num only
    linarith only [Real.log_two_lt_d9]
  exact (h.single (b := 4)).weaken le_rfl (by norm_num only)

private theorem family (hrh : RiemannHypothesis) : FamilyMassAbove 4 89.892 1401 := by
  have h : lowRow36.LowBound 4 1401 ((↑(4 : ℕ) : ℝ) * (2 * 89.892 / 3)) := by
    apply low_36_budget_4 hrh
    rw [low_36_four_1401]
    norm_num only
  exact h.family

/-- The second band needs only the uniform witness. The direct
scores from rows one and 36 cover all other inputs at cutoff 1401. -/
theorem fixedShort_second_band (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hw : UniformCell 88.67645 89.892) : LowInterval 88.67645 89.892 := by
  have hx : 1401 ≤ fixedShortCutoff 88.67645 := by
    have h :=
      fixedShort_at_rat (a := 1773529 / 20000) (m := 1401) (by norm_num only) 4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  exact
    LowInterval.band (by norm_num only) hx (single hg.riemann) (family hg.riemann)
      fun n hn ho hl hu ht ↦ hw n hn ho hl hu ht hg

end PseudoPrime.PrimeTestBounds.MillerRabin
