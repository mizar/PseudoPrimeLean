/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortScore

/-! # Updating a direct comparison when more prime bases are covered -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The gain at a newly covered knot is the positive part multiplied by
r + 1. Compare the two branches of the minimum according to the sign of z. -/
theorem knot_gain (r : ℕ) (z : ℤ) :
    (r : ℤ) * z = min ((r : ℤ) * z) (-z) + (r + 1 : ℤ) * max z 0 := by
  have hr : (0 : ℤ) ≤ r := Int.natCast_nonneg _
  rcases le_total z 0 with h | h
  · rw [max_eq_right h,
      min_eq_left ((mul_nonpos_of_nonneg_of_nonpos hr h).trans (neg_nonneg.mpr h)), mul_zero,
      add_zero]
  · rw [max_eq_left h, min_eq_right ((neg_nonpos.mpr h).trans (mul_nonneg hr h))]
    ring

/-- Weighted positive parts at both knots of a split record. This integer
depends only on the record and row, so both multipliers reuse it. -/
def DirectSplit.gain (b : DirectSplit) (a : ShortRow) : ℤ :=
  b.x * max (a.subLag (b.i / 32) (b.i % 32)) 0 + b.y * max (a.subLag (b.i / 32) (b.i % 32 + 1)) 0

/-- Every gain is nonnegative since both split weights are natural. -/
theorem DirectSplit.gain_nonneg (b : DirectSplit) (a : ShortRow) : 0 ≤ b.gain a := by
  exact
    add_nonneg (mul_nonneg (Int.natCast_nonneg _) (le_max_right _ _))
      (mul_nonneg (Int.natCast_nonneg _) (le_max_right _ _))

/-- Raising the cutoff from m to n adds a gain exactly when the base p
lies in (m,n]. The record error is unchanged, even for higher powers. -/
theorem DirectSplit.score_step (b : DirectSplit) (a : ShortRow) (r p : ℕ) {m n : ℕ} (h : m ≤ n) :
    b.score a r n p = b.score a r m p + (r + 1 : ℤ) * (if m < p ∧ p ≤ n then b.gain a else 0) := by
  by_cases hl : p ≤ m
  · simp only [score, knotTrace, hl, hl.trans h, ite_true, not_lt.mpr hl, false_and, ite_false,
      mul_zero, add_zero]
  by_cases hu : p ≤ n
  · simp only [score, knotTrace, gain, hu, hl, lt_of_not_ge hl, true_and, ite_true, ite_false]
    conv_lhs =>
      rw [knot_gain r (a.subLag (b.i / 32) (b.i % 32)),
        knot_gain r (a.subLag (b.i / 32) (b.i % 32 + 1))]
    ring
  · simp only [score, knotTrace, hl, hu, and_false, ite_false, mul_zero, add_zero]

/-- Sum all gains whose prime bases newly enter the cutoff interval (m,n].
All powers of one prime enter in the same update. -/
def directGain (a : ShortRow) (m n : ℕ) : ℤ :=
  directPairs fun p e ↦ if m < p ∧ p ≤ n then (directRecord p e).gain a else 0

/-- One shared update works for both character comparisons. Summing the
per-record identity preserves the integer scale exactly. -/
theorem direct_score_step (a : ShortRow) (r : ℕ) {m n : ℕ} (h : m ≤ n) :
    directScore a r n = directScore a r m + (r + 1 : ℤ) * directGain a m n := by
  unfold directScore directGain
  simp only [DirectSplit.score_step _ _ _ _ h, direct_pairs_add, direct_pairs_mul]

end PseudoPrime.PrimeTestBounds.MillerRabin
