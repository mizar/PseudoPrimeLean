/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowBeforeBand
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandFour
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandFourTail

/-! # The nonuniform cases in the first exceptional interval -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem single (hrh : RiemannHypothesis) : SingleMassAbove 4 73.194 800 := by
  have h : lowRow1.LowBound 1 800 ((73.194 + Real.log 4) / 2) := by
    apply low_one_bound_1 hrh
    rw [low_1_score_800, show (4 : ℝ) = 2 ^ 2 by norm_num only, Real.log_pow]
    norm_num only
    linarith only [Real.log_two_lt_d9]
  exact h.single (b := 4)

private theorem early (hrh : RiemannHypothesis) : FamilyMassAbove 4 71 800 := by
  have h : lowRow27.LowBound 4 800 ((↑(4 : ℕ) : ℝ) * (2 * 71 / 3)) := by
    apply low_27_bound_4 hrh
    rw [low_27_four_800]
    norm_num only
  exact h.family

private theorem late (hrh : RiemannHypothesis) : FamilyMassAbove 4 73.194 809 := by
  have h : lowRow27.LowBound 4 809 ((↑(4 : ℕ) : ℝ) * (2 * 73.194 / 3)) := by
    apply low_27_bound_4 hrh
    rw [low_27_four_809]
    norm_num only
  exact h.family

/-- Only the uniform triple witness is required on the first exceptional
interval. Row one controls the small index throughout. For larger indices
row 27 uses base 809 from height 71 onwards. -/
theorem fixedShort_first_band (hrh : RiemannHypothesis)
    (hw :
      ∀ n : ℕ,
        1 < n →
          Odd n →
          70.18113 ≤ Real.log n →
          Real.log n ≤ 73.194 →
          UniformKorseltTriple n → HasRejectingPrime n (fixedShortCutoff (Real.log n))) :
    LowInterval 24.5 73.194 := by
  apply (fixedShort_before_band hrh).join
  have h8 : 800 ≤ fixedShortCutoff 70.18113 := by
    have h :=
      fixedShort_at_rat (a := 7018113 / 100000) (m := 800) (by norm_num only) 4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  have h9 : 809 ≤ fixedShortCutoff 71 := by
    have h := fixedShort_at_rat (a := 71) (m := 809) (by norm_num only) 4 (by decide +kernel)
    norm_num only at h ⊢
    exact h
  refine LowInterval.join (b := 71) ?_ ?_
  · refine
      LowInterval.band (by norm_num only) h8 ((single hrh).weaken (by norm_num only) le_rfl)
        (early hrh) ?_
    exact fun n hn ho hl hu ↦ hw n hn ho hl (hu.trans (by norm_num only))
  refine
    LowInterval.band (by norm_num only) h9 ((single hrh).weaken le_rfl (by norm_num only))
      (late hrh) ?_
  exact fun n hn ho hl hu ↦ hw n hn ho (le_trans (by norm_num only) hl) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
