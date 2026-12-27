/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevFourier
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevLcmBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Monotonicity of the Chebyshev main term on the two rays -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At every x ≥ 3, psi(x) is at least one. Use 4 ≤ lcm(1,2,3) ≤ 8
and monotonicity. This controls the part of a left ray below x = 1
where the Fourier profile has been extended by zero. -/
theorem one_le_psi_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Chebyshev.psi x := by
  have h :=
    (Arithmetic.psi_bounds_of_lcm_pow_two (n := 3) (k := 2) (by decide +kernel)
        (by decide +kernel)).1
  norm_num only [Nat.cast_ofNat] at h
  exact
    le_trans (by linarith only [Real.log_two_gt_d9, h] : 1 ≤ Chebyshev.psi 3)
      (Chebyshev.psi_mono hx)

/-- At every nonnegative logarithmic coordinate y the profile restores
psi(exp y) exactly after removing the exponential factor and adding
the main term. This equality includes all prime-power jumps. -/
theorem psiProfile_restore (b : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (b * y) * psiProfile b y + Real.exp y = Chebyshev.psi (Real.exp y) := by
  rw [psiProfile, Set.indicator_of_mem hy, psiDamped, mul_left_comm, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, mul_one, sub_add_cancel]

/-- Moving a distance v > 0 to the right of log x increases psi. The
restored profile gives the exact shifted value for x ≥ 3, because
the entire right ray is in the domain of the original signal. -/
private theorem psi_ray_right {x v : ℝ} (hx : 3 ≤ x) (hv : 0 < v) (b : ℝ) :
    Chebyshev.psi x ≤
      Real.exp (b * (Real.log x + v)) * psiProfile b (Real.log x + v) +
        Real.exp (Real.log x + v) := by
  have hx1 : 1 ≤ x := by linarith only [hx]
  rw [psiProfile_restore b (add_nonneg (Real.log_nonneg hx1) hv.le)]
  apply Chebyshev.psi_mono
  exact
    (Real.exp_log (zero_lt_one.trans_le hx1)).symm.le.trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right hv.le))

/-- The reconstructed value at log x − v is at most psi(x) when x ≥ 3
and v > 0. Below zero it equals exp(log x − v), which is at most one.
Above zero use monotonicity, including the cutoff endpoint. -/
private theorem psi_ray_left {x v : ℝ} (hx : 3 ≤ x) (hv : 0 < v) (b : ℝ) :
    Real.exp (b * (Real.log x - v)) * psiProfile b (Real.log x - v) + Real.exp (Real.log x - v) ≤
      Chebyshev.psi x := by
  by_cases hy : 0 ≤ Real.log x - v
  · rw [psiProfile_restore b hy]
    apply Chebyshev.psi_mono
    exact
      (Real.exp_le_exp.mpr (sub_le_self _ hv.le)).trans
        (Real.exp_log (by linarith only [hx] : 0 < x)).le
  · rw [psiProfile, Set.indicator_of_notMem hy, mul_zero, zero_add]
    exact (Real.exp_le_one_iff.mpr (le_of_not_ge hy)).trans (one_le_psi_of_three_le hx)

/-- For x ≥ 3, sign d and v > 0, the shifted reconstructed value
multiplied by d bounds d times psi(x) from above. Split by sign and
apply the respective monotone half-line comparison. -/
theorem psi_ray_mono {x v d : ℝ} (hx : 3 ≤ x) (hd : d = 1 ∨ d = -1) (hv : 0 < v) (b : ℝ) :
    d * Chebyshev.psi x ≤
      d *
        (Real.exp (b * (Real.log x + d * v)) * psiProfile b (Real.log x + d * v) +
          Real.exp (Real.log x + d * v)) := by
  rcases hd with rfl | rfl
  · simpa only [one_mul] using psi_ray_right hx hv b
  · simpa only [neg_one_mul, ← sub_eq_add_neg, neg_le_neg_iff] using psi_ray_left hx hv b

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
