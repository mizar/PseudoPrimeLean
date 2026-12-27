/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleCompensationAbel

/-! # Logarithmic derivatives for the middle Gaussian Euler weight -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Differentiate a power times a polynomial in the reversed logarithm. -/
public theorem middle_log_poly_deriv (P : Polynomial ℝ) (b d : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ x ^ d * P.eval (b - Real.log x))
      (u ^ (d - 1) * (Polynomial.C d * P - P.derivative).eval (b - Real.log u)) u := by
  have hlog := (hasDerivAt_const u b).sub (Real.hasDerivAt_log hu.ne')
  have h :=
    (Real.hasDerivAt_rpow_const (p := d) (Or.inl hu.ne')).mul
      ((P.hasDerivAt (b - Real.log u)).comp u hlog)
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    zero_sub, Pi.sub_apply]
  rw [Real.rpow_sub_one hu.ne', div_eq_mul_inv]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
