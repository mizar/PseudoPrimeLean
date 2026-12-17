/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailBound

/-! # Integer tail adjustments shared across low cutoffs -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- The signed tail, endpoint and gamma terms on the direct score scale.
The anchor node is nonpositive, so its smaller multiplier product uses 0.04. -/
def tailAdjust (a : ShortRow) (r : ℕ) : ℤ :=
  let x := a.tailNode r 1210
  let p := a.tailSlope r 1210
  let q := a.tailSlope r 1599
  32 *
    (a.tailSum r 389 + 4000000000000000000 * x - 10400000000000000000 * (|2 * p - x| + |2 * q|) -
      r * a.G * gammaScale)

private theorem anchor_nonpos (a : ShortRow) (r : ℕ) : (a.tailNode r 1210 : ℝ) / a.W ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  apply Int.cast_nonpos.mpr
  unfold tailNode
  rcases le_total (a.lag 1210) 0 with h | h
  · exact (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h)
  · exact (min_le_right _ _).trans (neg_nonpos.mpr h)

/-- A single adjusted integer inequality gives the row comparison at
every cutoff. The correction is independent of the prime bound m. -/
theorem Valid.adjusted {a : ShortRow} (ha : a.Valid) (hl : a.s * a.n = 1600)
    (hrh : RiemannHypothesis) {r m : ℕ} (hr : 1 ≤ r) {D : ℝ}
    (h : D < ((directScore a r m : ℝ) + a.tailAdjust r) / (32 * a.W * 10 ^ 20)) :
    a.LowBound r m D := by
  apply ha.of_tail_sum hl hrh hr
  dsimp only
  have hw : (0 : ℝ) < a.W := Nat.cast_pos.mpr ha.positive
  rw [min_eq_right (by linarith only [anchor_nonpos a r]), ← mul_div_assoc (2 : ℝ), ← sub_div, ←
    mul_div_assoc (2 : ℝ), abs_div, abs_div, abs_of_pos hw]
  unfold tailAdjust at h
  dsimp only at h
  push_cast at h
  norm_num only [gammaScale] at h ⊢
  apply lt_of_lt_of_eq (add_lt_add_left h ((r : ℝ) * (a.G / (a.W : ℝ))))
  ring

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
