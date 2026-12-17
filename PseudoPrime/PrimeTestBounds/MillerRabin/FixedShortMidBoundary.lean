/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidChain

/-! # Boundary estimates at moving cuts and exact row knots -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The positive correction to the prime sum preserves any lower
bound obtained from the unshifted absolute error. -/
theorem corrected_of_abs {t B : ℝ} (h : |fixedPsiError t| ≤ B) : -B ≤ correctedPsiError t := by
  refine (abs_le.mp h).1.trans ?_
  rw [← shiftedPsiError_zero, ← shiftedPsiError_corrected, shiftedPsiError, shiftedPsiError]
  exact
    div_le_div_of_nonneg_right (add_le_add_right (by linarith only [Analysis.log_two_mul_pi_gt]) _)
      (Real.exp_pos _).le

/-- Up to logarithmic height 13.8155 the finite psi estimate
provides a constant signed lower bound throughout the moving interval. -/
theorem corrected_million {t : ℝ} (hl : 12.1 ≤ t) (hu : t ≤ 13.8155) :
    -0.716 ≤ correctedPsiError t := by
  rw [show -(0.716 : ℝ) = -(179 / 250) by norm_num only]
  exact corrected_of_abs (fixedPsiError_million hl hu)

/-- Above 15.395 each moving cell has a constant signed price, derived
from the RH estimate and the logarithm floor at its left endpoint. -/
theorem corrected_cell (hrh : RiemannHypothesis) {a b t : ℝ} (ha : 15.395 ≤ a) (hl : a ≤ t)
    (hu : t ≤ b) : -(b * (b - 4 * fixedPsiLogFloor a + 8.1) / 25.132) ≤ correctedPsiError t := by
  exact corrected_of_abs (fixedPsiError_cell hrh ha hl hu)

private theorem at_grid_knot {k n : ℕ} (hk : k < n) (y : ℕ → ℝ) :
    cellSpline n (1 / 100) y (k / 100) = y k := by
  have h :=
    cellSpline_line (by norm_num only : (0 : ℝ) < 1 / 100) hk
      (by
        apply le_of_eq; ring : 1 / 100 * (k : ℝ) ≤ k / 100)
      (by linarith only : (k : ℝ) / 100 ≤ 1 / 100 * (k + 1)) y (Set.left_mem_Icc.mpr le_rfl)
  dsimp only at h
  rw [h]
  ring

/-- At a grid knot before the last one the test is the normalized lag.
Use this at the common anchor and each integral cut. -/
theorem ShortRow.test_knot (a : ShortRow) {k : ℕ} (hk : k < a.s * a.n) :
    a.test (k / 100) = (a.lag k : ℝ) / a.W := by exact at_grid_knot hk a.node

/-- At a grid knot the interpolated free weight equals the normalized
minimum, so its boundary penalty needs only one integer. -/
theorem ShortRow.Valid.free_knot {a : ShortRow} (ha : a.Valid) {k : ℕ} (hk : k < a.s * a.n) :
    a.free (k / 100) = (a.tailNode 3 k : ℝ) / a.W := by
  rw [← ha.mid_free, midSpline, at_grid_knot hk]
  rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
