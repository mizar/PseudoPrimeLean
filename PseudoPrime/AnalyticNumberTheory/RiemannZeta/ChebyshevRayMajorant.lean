/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayBound
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayDisplacement
import PseudoPrime.Analysis.ExponentialRayMajorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Bounding a one-sided second moment by the error at the center -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Moving the exponential factor of the restored signal into
a normalized square gives the half-line weight at rate p−2bd.
The equality is algebraic and holds for either sign, including
points below the cutoff. -/
private theorem ray_weight_square (b p d L v X u : ℝ) :
    (Real.exp (b * L) / X) ^ 2 * (Real.exp (-(p - 2 * b * d) * v) * u ^ 2) =
      Real.exp (-p * v) * (Real.exp (b * (L + d * v)) * u / X) ^ 2 := by
  have he :
    Real.exp (b * L) ^ 2 * Real.exp (-(p - 2 * b * d) * v) =
      Real.exp (-p * v) * Real.exp (b * (L + d * v)) ^ 2 := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [div_pow, div_pow, mul_pow, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc (Real.exp _ ^ 2),
    ← mul_assoc (Real.exp (-p * v)), he]

/-- Above log x = 2, use the logarithmic displacement estimate
to majorize the integrand of a normalized second moment pointwise.
The resulting affine majorant before squaring has just the
constant and exp(2v)−1 terms, uniformly for both signs. -/
private theorem psi_ray_sq_point {x d v : ℝ} (hx : 1 ≤ x) (hl : 2 ≤ Real.log x)
    (hd : d = 1 ∨ d = -1) (hv : 0 < v) (b p : ℝ) :
    (Real.exp (b * Real.log x) / Real.sqrt x) ^ 2 *
        (Real.exp (-(p - 2 * b * d) * v) * psiProfile b (Real.log x + d * v) ^ 2) ≤
      Real.exp (-p * v) *
        ((|Chebyshev.psi x - x| + Real.log x) / Real.sqrt x +
            (x * Real.log x + 1) / 2 / Real.sqrt x * (Real.exp (2 * v) - 1)) ^
          2 := by
  have hX := Real.sqrt_nonneg x
  rw [ray_weight_square, ← sq_abs]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_div, abs_of_nonneg hX, div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right (psi_ray_displacement hx hl hd hv.le b) hX

/-- For b > 1, T > 2b−1, T > 5 and log x ≥ 2 the second moment
in either direction is bounded by the square of a closed expression.
Apply the exact second moment of the exponential displacement with
rate p = T+d. The upper estimate requires no zero hypothesis. -/
theorem psi_ray_second_upper {x b d T : ℝ} (hx : 1 ≤ x) (hl : 2 ≤ Real.log x) (hb : 1 < b)
    (hT : 2 * b - 1 < T) (ht : 5 < T) (hd : d = 1 ∨ d = -1) :
    psiRaySecond b T x d ≤
      ((|Chebyshev.psi x - x| + Real.log x) / Real.sqrt x +
          (x * Real.log x + 1) / 2 / Real.sqrt x * Real.sqrt (8 / ((T + d - 4) * (T + d - 2)))) ^
        2 := by
  have hp : 4 < T + d := by rcases hd with rfl | rfl <;> linarith only [ht]
  have hr := (psiRay_rates hb hT hd).2.2.2
  have hi := Analysis.integrableOn_ray (psiProfile_sq_integrable hb) hr hd (Real.log x)
  have hX := Real.sqrt_nonneg x
  have ha := div_nonneg (add_nonneg (abs_nonneg (Chebyshev.psi x - x)) (Real.log_nonneg hx)) hX
  have hc :=
    div_nonneg
      (div_nonneg (add_nonneg (mul_nonneg (zero_le_one.trans hx) (Real.log_nonneg hx)) zero_le_one)
        zero_le_two)
      hX
  rw [psiRaySecond, rayValue_psiCovariance hb hr hd, mul_left_comm _ (T + d), ←
    MeasureTheory.integral_const_mul]
  exact
    Analysis.ray_majorant hp ha hc (hi.const_mul _) fun _ hv =>
      psi_ray_sq_point hx hl hd hv b (T + d)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
