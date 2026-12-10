/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticHistoryStep
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGapClosure
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFixedTail
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedExplicitTail
import Mathlib.Tactic.NormNum

/-! # Cumulative bounds from the refined global and tail coefficients -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The global quadratic cutoff also covers bottom inputs through the floor of two. -/
private noncomputable def globalHistoryBound (L : ℝ) : ℝ :=
  max 2 (0.27006127589021 * L ^ 2)

/-- Tail entrances and coefficients, in order of increasing entrance.
The last two steps are handled separately to certify absorption at the final entrance. -/
private noncomputable def earlierTailSteps : List (ℝ × ℝ) :=
  [(4 * 10 ^ 13, 0.2700612758902), (1.2 * 10 ^ 14, 0.27006127589), (3.4 * 10 ^ 14, 0.2700612758899),
    (5.1 * 10 ^ 15, 0.27006127588983), (2.8 * 10 ^ 17, 0.270061275889822),
    (2 * 10 ^ 18, 0.2700612758898218), (1.2 * 10 ^ 19, 0.27006127588982176)]

/-- Apply a tail row while retaining the bound for inputs before its entrance. -/
private noncomputable def applyTailStep (B : ℝ → ℝ) (row : ℝ × ℝ) : ℝ → ℝ :=
  quadraticHistoryStep B row.1 row.2

/-- The bound before the final tail also includes the entrance at `3.1 * 10^20`. -/
private noncomputable def beforeFinalTail (L : ℝ) : ℝ :=
  quadraticHistoryStep (earlierTailSteps.foldl applyTailStep globalHistoryBound) (3.1 * 10 ^ 20)
    0.270061275889821752 L

/-- At a logarithmic cutoff, combine the global quadratic with all the certified
refined tails. Each step retains the preceding bound at its own entrance. -/
public noncomputable def refinedCumulativeBound (L : ℝ) : ℝ :=
  quadraticHistoryStep beforeFinalTail (10 ^ 25) 0.2700612758898217516112 L

/-- GRH gives the earlier common-scale bound at every logarithmic cutoff.
Use the global criterion and the canonical witness's unconditional minimality. -/
private theorem refined_global_least_bound
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (L : ℝ) (hL : Real.log n ≤ L) :
    (compositeLeastPrime n : ℝ) ≤ globalHistoryBound L := by
  have h : (compositeLeastPrime n : ℝ) ≤ max 2 (0.27006127589021 * Real.log n ^ 2) := by
    by_contra hb
    apply hc ((refined_prime_criterion_27006127589021 hGRH hn ho).mp ?_)
    intro p hp hcut
    by_contra hfail
    have hm := (compositeLeastPrime_spec_unconditional hn ho hc).2.2 p hp hfail
    exact hb ((Nat.cast_le.mpr hm).trans hcut)
  have hs := pow_le_pow_left₀ (Real.log_pos (Nat.one_lt_cast.mpr hn)).le hL 2
  exact h.trans (max_le_max_left _ (mul_le_mul_of_nonneg_left hs (by norm_num only)))

/-- A common-scale bound is nonnegative and bounds the least witness of each
odd composite whose logarithm lies below the given cutoff. -/
private def IsHistoryBound (B : ℝ → ℝ) : Prop :=
  (∀ L, 0 ≤ B L) ∧
    ∀ {n : ℕ}, 1 < n → Odd n → ¬n.Prime → ∀ L, Real.log n ≤ L → (compositeLeastPrime n : ℝ) ≤ B L

/-- A certified tail row has a nonnegative entrance and coefficient, and a
strict rejecting-prime bound on the entire half-line. -/
private def IsTailStep (row : ℝ × ℝ) : Prop :=
  0 ≤ row.1 ∧
    0 ≤ row.2 ∧
    ∀ {n : ℕ},
      1 < n →
        Odd n →
        ¬n.Prime →
        row.1 ≤ Real.log n →
        ∃ p : ℕ,
          p.Prime ∧
            (p : ℝ) < row.2 * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n)

/-- A certified row preserves the common-scale bound by retaining the earlier
bound at the entrance and applying the witness above it. -/
private theorem isHistoryBound_step {B : ℝ → ℝ} {row : ℝ × ℝ} (hB : IsHistoryBound B)
    (hrow : IsTailStep row) : IsHistoryBound (applyTailStep B row) := by
  refine ⟨quadraticHistory_nonneg hB.1 hrow.2.1, ?_⟩
  exact
    quadraticHistory_bound hrow.1 hrow.2.1 hB.2
      (fun hn ho hc ht ↦ Exists.imp (fun _ h ↦ ⟨h.1, h.2.1.le, h.2.2⟩) (hrow.2.2 hn ho hc ht))

/-- Match each of the earlier rows with its already proven GRH tail. -/
private theorem earlierTailSteps_valid
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {row : ℝ × ℝ}
    (h : row ∈ earlierTailSteps) : IsTailStep row := by
  simp only [earlierTailSteps, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num only, by norm_num only, refined_tail_2700612758902 hGRH⟩
  · exact ⟨by norm_num only, by norm_num only, refined_tail_27006127589 hGRH⟩
  · exact ⟨by norm_num only, by norm_num only, refined_tail_2700612758899 hGRH⟩
  · exact ⟨by norm_num only, by norm_num only, refined_tail_27006127588983 hGRH⟩
  · exact ⟨by norm_num only, by norm_num only, refined_tail_270061275889822 hGRH⟩
  · exact ⟨by norm_num only, by norm_num only, refined_tail_2700612758898218 hGRH⟩
  · exact ⟨by norm_num only, by norm_num only, refined_tail_27006127588982176 hGRH⟩

/-- Iterating certified rows gives a common-scale bound, by induction on the list. -/
private theorem isHistoryBound_fold {B : ℝ → ℝ} {rows : List (ℝ × ℝ)} (hB : IsHistoryBound B)
    (hrows : ∀ row ∈ rows, IsTailStep row) : IsHistoryBound (rows.foldl applyTailStep B) := by
  induction rows generalizing B with
  | nil => exact hB
  | cons row rest ih =>
    exact
      ih (isHistoryBound_step hB (hrows row List.mem_cons_self))
        (fun later h ↦ hrows later (List.mem_cons_of_mem row h))

/-- The iterated history never exceeds its initial bound at any given cutoff. -/
private theorem fold_le_initial (rows : List (ℝ × ℝ)) (B : ℝ → ℝ) (L : ℝ) :
    rows.foldl applyTailStep B L ≤ B L := by
  induction rows generalizing B with
  | nil => exact le_rfl
  | cons row rest ih => exact (ih (applyTailStep B row)).trans (min_le_left _ _)

/-- Assemble the certified history for all cutoffs under GRH. -/
private theorem refinedHistory_valid
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    IsHistoryBound refinedCumulativeBound := by
  have hglobal : IsHistoryBound globalHistoryBound :=
    ⟨fun _ ↦ (by norm_num only : (0 : ℝ) ≤ 2).trans (le_max_left _ _),
      refined_global_least_bound hGRH⟩
  have hprior := isHistoryBound_fold hglobal (fun _ h ↦ earlierTailSteps_valid hGRH h)
  exact
    isHistoryBound_step (row := (10 ^ 25, 0.2700612758898217516112))
      (isHistoryBound_step (row := (3.1 * 10 ^ 20, 0.270061275889821752)) hprior
        ⟨by norm_num only, by norm_num only, refined_tail_270061275889821752 hGRH⟩)
      ⟨by norm_num only, by norm_num only, refined_tail_witness_strict hGRH⟩

/-- Under GRH the cumulative maximum through `N` is bounded by the history-aware
quadratic cutoff at any logarithmic upper bound `L` for `N`.
Apply the history step to each odd composite and take the finite supremum. -/
public theorem cumulative_refined_bound
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {N : ℕ} {L : ℝ}
    (hL : Real.log N ≤ L) : (cumulativeLeastPrime N : ℝ) ≤ refinedCumulativeBound L := by
  apply cumulativeLeastPrime_le_of_pointwise
  intro n hnN
  have h := refinedHistory_valid hGRH
  by_cases hn : 1 < n ∧ Odd n ∧ ¬n.Prime
  · have hlog :=
      (Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn.1)) (Nat.cast_le.mpr hnN)).trans hL
    exact h.2 hn.1 hn.2.1 hn.2.2 L hlog
  · rw [compositeLeastPrime, ite_eq_right (fun hc ↦ (hn hc).elim), Nat.cast_zero]
    exact h.1 L

/-- The later tails can only improve the envelope of the earlier rows. -/
private theorem refinedCumulativeBound_le_earlier (L : ℝ) :
    refinedCumulativeBound L ≤ earlierTailSteps.foldl applyTailStep globalHistoryBound L :=
  (min_le_left (beforeFinalTail L) _).trans (min_le_left _ _)

/-- The first tail bounds the cumulative maximum once the cutoff has advanced
one unit beyond its entrance. Later rows can only improve this bound. -/
public theorem cumulative_refined_first_sharp
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {N : ℕ} {L : ℝ}
    (hL : Real.log N ≤ L) (hU : 4 * 10 ^ 13 + 1 ≤ L) :
    (cumulativeLeastPrime N : ℝ) ≤ 0.2700612758902 * L ^ 2 := by
  have hfirst :=
    fold_le_initial earlierTailSteps.tail
      (applyTailStep globalHistoryBound (4 * 10 ^ 13, 0.2700612758902)) L
  have habs :=
    quadraticHistory_absorbed (C := 0.2700612758902) (by norm_num only) (by norm_num only) hU
      (show globalHistoryBound (4 * 10 ^ 13) ≤ _ from max_le (by norm_num only) (by norm_num only))
  exact
    ((cumulative_refined_bound hGRH hL).trans (refinedCumulativeBound_le_earlier L)).trans
      (hfirst.trans habs)

/-- The global coefficient also gives the cumulative quadratic bound with
coefficient 0.2700612758907 from the logarithmic cutoff `7.6 * 10^12 + 1`. -/
public theorem cumulative_refined_first_tail
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {N : ℕ} {L : ℝ}
    (hL : Real.log N ≤ L) (hU : 7.6 * 10 ^ 12 + 1 ≤ L) :
    (cumulativeLeastPrime N : ℝ) ≤ 0.2700612758907 * L ^ 2 := by
  have hsq := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 7.6 * 10 ^ 12 + 1) hU 2
  have hsmall := mul_le_mul_of_nonneg_left hsq (by norm_num only : (0 : ℝ) ≤ 0.2700612758907)
  exact
    ((cumulative_refined_bound hGRH hL).trans (refinedCumulativeBound_le_earlier L)).trans
      ((fold_le_initial earlierTailSteps globalHistoryBound L).trans
        (max_le
          ((by norm_num only : (2 : ℝ) ≤ 0.2700612758907 * (7.6 * 10 ^ 12 + 1) ^ 2).trans hsmall)
          (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))))

/-- The penultimate tail quadratic already bounds the full history at the
final entrance. The global bound at the earlier entrance is smaller. -/
private theorem beforeFinalTail_at_entrance :
    beforeFinalTail (10 ^ 25) ≤ 0.270061275889821752 * (10 ^ 25 : ℝ) ^ 2 := by
  apply quadraticHistory_absorbed (by norm_num only) (by norm_num only) le_rfl
  exact
    (fold_le_initial earlierTailSteps globalHistoryBound _).trans
      (max_le (by norm_num only) (by norm_num only))

/-- Under GRH the fixed tail coefficient bounds the cumulative maximum when
`L ≥ 10^25 + 7198367`. At that cutoff the final quadratic absorbs the
history supplied by the preceding certified tail. -/
public theorem cumulative_refined_tail_sharp
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {N : ℕ} {L : ℝ}
    (hL : Real.log N ≤ L) (hU : 10 ^ 25 + 7198367 ≤ L) :
    (cumulativeLeastPrime N : ℝ) ≤ 0.2700612758898217516112 * L ^ 2 :=
  (cumulative_refined_bound hGRH hL).trans
    (quadraticHistory_absorbed (C := 0.2700612758898217516112) (by norm_num only) (by norm_num only)
      hU (beforeFinalTail_at_entrance.trans (by norm_num only)))

/-- Starting at the explicit logarithmic cutoff `10^25 + 17000741512713`, the smaller
tail quadratic already dominates the entrance history. The rational comparison
therefore removes the history term at this and every later cutoff. -/
public theorem cumulative_refined_tail_bound
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {N : ℕ} {L : ℝ}
    (hL : Real.log N ≤ L) (hU : 10 ^ 25 + 17000741512713 ≤ L) :
    (cumulativeLeastPrime N : ℝ) ≤ 0.2700612758898217516112 * L ^ 2 :=
  cumulative_refined_tail_sharp hGRH hL
    ((by norm_num only : (10 ^ 25 + 7198367 : ℝ) ≤ 10 ^ 25 + 17000741512713).trans hU)

end PseudoPrime.PrimeTestBounds.MillerRabin
