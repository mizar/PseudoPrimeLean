/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayMajorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An explicit reverse comparison for the fixed-line covariance -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For T > 5 and x ≥ exp(2) the reverse error in the fixed-line
bound is at most this expression. The first term is the possible
endpoint jump, the second uses the exact second moment of the
exponential displacement at the slower of the two rates. -/
noncomputable def psiRaySlack (T x : ℝ) : ℝ :=
  Real.log x / Real.sqrt x +
    (x * Real.log x + 1) / 2 / Real.sqrt x * Real.sqrt (8 / ((T - 5) * (T - 3)))

/-- For x ≥ 1 the explicit reverse error is nonnegative. This
ensures that the square bound can be inverted when taking the
maximum of the two second moments. -/
theorem psiRaySlack_nonneg {x : ℝ} (hx : 1 ≤ x) (T : ℝ) : 0 ≤ psiRaySlack T x := by
  have hX := Real.sqrt_nonneg x
  have hl := Real.log_nonneg hx
  exact
    add_nonneg (div_nonneg hl hX)
      (mul_nonneg
        (div_nonneg
          (div_nonneg (add_nonneg (mul_nonneg (zero_le_one.trans hx) hl) zero_le_one) zero_le_two)
          hX)
        (Real.sqrt_nonneg _))

/-- For T > 5 and d a sign the square root of the displacement
second moment is largest for d = −1. Compare the two positive
factors in the denominator individually. -/
private theorem ray_rate_root {T d : ℝ} (ht : 5 < T) (hd : d = 1 ∨ d = -1) :
    Real.sqrt (8 / ((T + d - 4) * (T + d - 2))) ≤ Real.sqrt (8 / ((T - 5) * (T - 3))) := by
  have hl : -1 ≤ d := by rcases hd with rfl | rfl <;> norm_num only
  have h5 := sub_pos.mpr ht
  have h3 : 0 < T - 3 := by linarith only [ht]
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_left (by norm_num only) (mul_pos h5 h3)
  exact mul_le_mul (by linarith only [hl]) (by linarith only [hl]) h3.le (by linarith only [hl, ht])

/-- For x ≥ exp(2), b > 1 and T above both 2b−1 and 5, the square
root of either second moment lies below the normalized absolute
error plus the closed reverse error. Use the slower rate to remove
the dependence of the upper bound on the direction d. -/
theorem psi_ray_second_root {x b d T : ℝ} (hx : 1 ≤ x) (hl : 2 ≤ Real.log x) (hb : 1 < b)
    (hT : 2 * b - 1 < T) (ht : 5 < T) (hd : d = 1 ∨ d = -1) :
    Real.sqrt (psiRaySecond b T x d) ≤ |Chebyshev.psi x - x| / Real.sqrt x + psiRaySlack T x := by
  have hX := Real.sqrt_nonneg x
  have hc :=
    div_nonneg
      (div_nonneg (add_nonneg (mul_nonneg (zero_le_one.trans hx) (Real.log_nonneg hx)) zero_le_one)
        zero_le_two)
      hX
  have ha := div_nonneg (add_nonneg (abs_nonneg (Chebyshev.psi x - x)) (Real.log_nonneg hx)) hX
  have hu :=
    Real.sqrt_le_iff.mpr
      ⟨add_nonneg ha (mul_nonneg hc (Real.sqrt_nonneg _)), psi_ray_second_upper hx hl hb hT ht hd⟩
  rw [psiRaySlack, ← add_assoc, ← add_div]
  exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left (ray_rate_root ht hd) hc) _)

/-- For every x ≥ exp(2), b > 1 and T above both 2b−1 and 5,
the larger root mean square from the fixed covariance is at most
the normalized absolute error plus the explicit slack. Choose
the larger of the two directions, without assuming RH. -/
theorem psi_ray_root_le {x b T : ℝ} (hx : 1 ≤ x) (hl : 2 ≤ Real.log x) (hb : 1 < b)
    (hT : 2 * b - 1 < T) (ht : 5 < T) :
    psiRayRoot b T x ≤ |Chebyshev.psi x - x| / Real.sqrt x + psiRaySlack T x := by
  rw [psiRayRoot]
  rcases le_total (psiRaySecond b T x 1) (psiRaySecond b T x (-1)) with h | h
  · rw [max_eq_right h]
    exact psi_ray_second_root hx hl hb hT ht (Or.inr rfl)
  · rw [max_eq_left h]
    exact psi_ray_second_root hx hl hb hT ht (Or.inl rfl)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
