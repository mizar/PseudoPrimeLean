/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayRange
import PseudoPrime.Analysis.ExponentialRayRight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A right-ray comparison for a general increment bound -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Reweight the right increment for x ≥ 1 with p = T+1.
Restoring the profile after an affine increment bound gives an estimate
with rates p and p−2 only. This pointwise bound is integrated
without taking an absolute value of the zeta factor. -/
private theorem psi_right_point {x T p v U V : ℝ} (hx : 1 ≤ x) (he : p = T + 1) (hv : 0 < v) (b : ℝ)
    (hg :
      Chebyshev.psi (Real.exp (Real.log x + v)) - Chebyshev.psi x ≤
        U + V / 2 * (Real.exp (2 * v) - 1)) :
    Real.exp (b * Real.log x) * (Real.exp (-(p - b) * v) * psiProfile b (Real.log x + v)) +
        x * Real.exp (-T * v) ≤
      (Chebyshev.psi x + U - V / 2) * Real.exp (-p * v) + V / 2 * Real.exp (-(p - 2) * v) := by
  have hu := mul_le_mul_of_nonneg_right hg (Real.exp_pos (-p * v)).le
  have h1 :
    Real.exp (b * (Real.log x + v)) * Real.exp (-p * v) =
      Real.exp (b * Real.log x) * Real.exp (-(p - b) * v) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have h2 : Real.exp (Real.log x + v) * Real.exp (-p * v) = x * Real.exp (-T * v) := by
    rw [← Real.exp_add,
      show Real.log x + v + -p * v = Real.log x + -T * v by
        rw [he]; ring,
      Real.exp_add, Real.exp_log (zero_lt_one.trans_le hx)]
  have h3 : Real.exp (2 * v) * Real.exp (-p * v) = Real.exp (-(p - 2) * v) := by
    rw [← Real.exp_add, show 2 * v + -p * v = -(p - 2) * v by ring]
  rw [← psiProfile_restore b (add_nonneg (Real.log_nonneg hx) hv.le)] at hu
  rw [← mul_assoc, ← h1, ← h2, ← h3]
  linarith only [hu]

/-- For b > 1, T > 2b−1 and x ≥ 1, the first moment in direction
1 plus √x/T exceeds the normalized error by at most (U+V/(T−1))/√x
if the right increments are bounded by U+V(exp(2v)−1)/2 for v > 0.
Integrate the right increment estimate and divide by √x only after
the main term has been estimated. -/
theorem psi_ray_bracket {x b T U V : ℝ} (hx : 1 ≤ x) (hb : 1 < b) (hT : 2 * b - 1 < T)
    (hg :
      ∀ v : ℝ,
        0 < v →
          Chebyshev.psi (Real.exp (Real.log x + v)) - Chebyshev.psi x ≤
            U + V / 2 * (Real.exp (2 * v) - 1)) :
    psiRayFirst b T x 1 + Real.sqrt x / T ≤
      (Chebyshev.psi x - x) / Real.sqrt x + (U + V / (T - 1)) / Real.sqrt x := by
  have hc := (psiRay_rates hb hT (d := 1) (Or.inl rfl)).2.2.1
  have hi :=
    Analysis.integrableOn_ray (psiProfile_integrable_one_lt hb) hc (d := 1) (Or.inl rfl)
      (Real.log x)
  rw [psiRayFirst, rayValue_psiZetaLine hb hc (Or.inl rfl)]
  simp only [mul_one, one_mul] at hi ⊢
  have hp : 2 < T + 1 := by linarith only [hb, hT]
  have hu :=
    Analysis.ray_right_integral hp rfl hi (fun v hv => psi_right_point hx rfl hv b (hg v hv))
  rw [mul_div_cancel₀ _ (by norm_num only : (2 : ℝ) ≠ 0)] at hu
  have hX := Real.sqrt_pos.mpr (zero_lt_one.trans_le hx)
  rw [← mul_le_mul_iff_of_pos_right hX, add_mul _ _ (Real.sqrt x), add_mul _ _ (Real.sqrt x),
    mul_right_comm _ _ (Real.sqrt x), div_mul_cancel₀ _ hX.ne', div_mul_eq_mul_div,
    Real.mul_self_sqrt (zero_le_one.trans hx), div_mul_cancel₀ _ hX.ne', div_mul_cancel₀ _ hX.ne']
  linarith only [hu]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
