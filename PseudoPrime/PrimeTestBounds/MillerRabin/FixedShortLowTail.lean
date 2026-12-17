/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowBound

/-! # Integrated error and coarse interpolation on the low tail -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The low tail has fixed endpoints. Charge the outer slopes at rate
0.104 and retain the one-sided anchor at 12.1. The test vanishes at 16. -/
theorem LogCellLower.low_end {v : ℝ → ℝ} {p q L : ℝ} (h : LogCellLower v 0 12.1 16 p q L)
    (hz : v 16 = 0) (hr : RiemannHypothesis) :
    L + min (0.02 * v 12.1) (0.04 * v 12.1) - 0.104 * (|2 * p - v 12.1| + |2 * q|) ≤
      logCellMass v 12.1 16 := by
  have he :=
    h.endpoints (integratedPsiError_plain hr le_rfl).le
      (integratedPsiError_plain hr (by norm_num only : (12.1 : ℝ) ≤ 16)).le
  rw [hz, sub_zero, mul_zero, shiftedPsiError_zero 12.1] at he
  rcases le_total 0 (v 12.1) with hx | hx
  · linarith only [he, min_le_left (0.02 * v 12.1) (0.04 * v 12.1),
      mul_le_mul_of_nonneg_right fixedPsiError_anchor.2.le hx]
  · linarith only [he, min_le_right (0.02 * v 12.1) (0.04 * v 12.1),
      mul_le_mul_of_nonpos_right fixedPsiError_anchor.1.le hx]

namespace ShortRow

/-- Piecewise affine lower trace obtained by taking the worse endpoint
at every hundredth of a log unit before interpolation. -/
noncomputable def lowerTrace (a : ShortRow) (r : ℕ) : ℝ → ℝ :=
  cellSpline (a.s * a.n) (1 / 100) (fun i ↦ min (r * a.node i) (-a.node i))

/-- Nonnegative hat weights preserve both inequalities, even if the
actual test changes sign in the interior of a coarse cell. -/
theorem lower_trace_le (a : ShortRow) (r : ℕ) (x : ℝ) :
    a.lowerTrace r x ≤ min (r * a.test x) (-a.test x) := by
  unfold lowerTrace test cellSpline
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hp (i : ℕ) : 0 ≤ splineGridHat (x / (1 / 100) - i) := le_max_left _ _
  apply le_min
  · apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hp i)
  · apply Finset.sum_le_sum
    intro i _
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hp i)

variable {a : ShortRow}

/-- The last correlation lag is zero, so the interpolated lower trace
at log height 16 vanishes for every low row. -/
theorem Valid.lower_end (ha : a.Valid) (hl : a.s * a.n = 1600) (r : ℕ) : a.lowerTrace r 16 = 0 := by
  have he : a.node (a.s * a.n) = 0 := by
    rw [node, ← ha.knot, gridLag, Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_div]
  unfold lowerTrace cellSpline
  apply Finset.sum_eq_zero
  intro i hi
  rcases (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).eq_or_lt with h | h
  · subst i
    simp only [he, mul_zero, neg_zero, min_self, zero_mul]
  · have ht : (i : ℝ) + 1 ≤ 1600 := by exact_mod_cast hl ▸ Nat.succ_le_of_lt h
    have hz : 1 - |(16 : ℝ) / (1 / 100) - i| ≤ 0 := by
      linarith only [ht, le_abs_self ((16 : ℝ) / (1 / 100) - i)]
    rw [splineGridHat, max_eq_left hz, mul_zero]

/-- A lower estimate on the coarse tail, combined with the scaled
integer score and the row's gamma budget, supplies a full low comparison. -/
theorem Valid.of_integrated (ha : a.Valid) (hl : a.s * a.n = 1600) (hrh : RiemannHypothesis)
    {r m : ℕ} (hr : 1 ≤ r) {D p q L : ℝ} (hc : LogCellLower (a.lowerTrace r) 0 12.1 16 p q L)
    (hm :
      D + r * ((a.G : ℝ) / a.W) <
        (directScore a r m : ℝ) / (32 * a.W * 10 ^ 20) +
          (L + min (0.02 * a.lowerTrace r 12.1) (0.04 * a.lowerTrace r 12.1) -
            0.104 * (|2 * p - a.lowerTrace r 12.1| + |2 * q|))) :
    a.LowBound r m D := by
  exact
    ⟨ha, hl, hr, a.lowerTrace r, _, fun t _ ↦ a.lower_trace_le r t,
      hc.low_end (ha.lower_end hl r) hrh, hm⟩

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
