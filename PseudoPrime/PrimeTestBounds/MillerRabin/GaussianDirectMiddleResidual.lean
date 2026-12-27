/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Direct middle residual and its signed curvature -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The polynomial left after differentiating a term weighted by `exp(-r*x)`. -/
@[expose]
public noncomputable def gaussianDecayDeriv (r : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P.derivative - Polynomial.C r * P

/-- Differentiate one polynomial-exponential term without losing its sign. -/
private theorem gaussian_decay_hasDerivAt (r : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-r * t) * P.eval t)
      (Real.exp (-r * x) * (gaussianDecayDeriv r P).eval x) x := by
  have he := ((hasDerivAt_id x).const_mul (-r)).exp
  have h := he.mul (P.hasDerivAt x)
  convert h using 1
  · rfl
  · simp only [gaussianDecayDeriv, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      id_eq, mul_one]
    ring

/-- A finite sum of exponential terms with fixed rates and polynomial profiles. -/
@[expose]
public noncomputable def gaussianDecaySum {m : ℕ} (r : Fin m → ℝ) (P : Fin m → Polynomial ℝ)
    (x : ℝ) : ℝ :=
  ∑ i, Real.exp (-r i * x) * (P i).eval x

/-- Differentiate every term of the finite sum once. -/
private theorem gaussian_decay_sum_deriv {m : ℕ} (r : Fin m → ℝ) (P : Fin m → Polynomial ℝ)
    (x : ℝ) :
    HasDerivAt (gaussianDecaySum r P)
      (gaussianDecaySum r (fun i ↦ gaussianDecayDeriv (r i) (P i)) x) x := by
  have h := HasDerivAt.sum (u := Finset.univ) (fun i _ ↦ gaussian_decay_hasDerivAt (r i) (P i) x)
  convert h using 1
  · funext t
    simp only [gaussianDecaySum, Finset.sum_apply]
  · rfl

/-- The middle residual at a fixed scale. The slope already includes the
linear conductor cost and the sum contains the signed decay profiles. -/
@[expose]
public noncomputable def gaussianMidResidual {m : ℕ} (s b β : ℝ) (r : Fin m → ℝ)
    (P : Fin m → Polynomial ℝ) (x : ℝ) : ℝ :=
  s * Real.exp (x / 2) + b - (β / 4) * x ^ 2 - gaussianDecaySum r P x

/-- The first derivative of the direct middle residual. -/
@[expose]
public noncomputable def gaussianMidResidualDeriv {m : ℕ} (s β : ℝ) (r : Fin m → ℝ)
    (P : Fin m → Polynomial ℝ) (x : ℝ) : ℝ :=
  (s / 2) * Real.exp (x / 2) - (β / 2) * x -
    gaussianDecaySum r (fun i ↦ gaussianDecayDeriv (r i) (P i)) x

/-- In the curvature estimate, the conductor and quadratic pieces retain
their signs, and each decay profile is differentiated twice. -/
@[expose]
public noncomputable def gaussianMidResidualCurv {m : ℕ} (s β : ℝ) (r : Fin m → ℝ)
    (P : Fin m → Polynomial ℝ) (x : ℝ) : ℝ :=
  (s / 4) * Real.exp (x / 2) - β / 2 -
    gaussianDecaySum r (fun i ↦ gaussianDecayDeriv (r i) (gaussianDecayDeriv (r i) (P i))) x

/-- The real residual is differentiable with the explicit first derivative. -/
public theorem gaussian_mid_residual_deriv {m : ℕ} (s b β : ℝ) (r : Fin m → ℝ)
    (P : Fin m → Polynomial ℝ) (x : ℝ) :
    HasDerivAt (gaussianMidResidual s b β r P) (gaussianMidResidualDeriv s β r P x) x := by
  have he := ((hasDerivAt_id x).div_const (2 : ℝ)).exp.const_mul s
  have hq := ((hasDerivAt_id x).pow 2).const_mul (β / 4)
  have h := (((he.add_const b).sub hq).sub (gaussian_decay_sum_deriv r P x))
  convert h using 1
  · rfl
  · simp only [gaussianMidResidualDeriv, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring

/-- Differentiating the first derivative yields the signed curvature formula. -/
public theorem gaussian_mid_residual_curv {m : ℕ} (s β : ℝ) (r : Fin m → ℝ)
    (P : Fin m → Polynomial ℝ) (x : ℝ) :
    HasDerivAt (gaussianMidResidualDeriv s β r P) (gaussianMidResidualCurv s β r P x) x := by
  have he := ((hasDerivAt_id x).div_const (2 : ℝ)).exp.const_mul (s / 2)
  have hq := (hasDerivAt_id x).const_mul (β / 2)
  have h := (he.sub hq).sub (gaussian_decay_sum_deriv r (fun i ↦ gaussianDecayDeriv (r i) (P i)) x)
  convert h using 1
  · rfl
  · simp only [gaussianMidResidualCurv, id_eq, mul_one]
    ring

/-- The explicit second derivative of the polynomial part of a weighted term. -/
public theorem gaussian_decay_deriv_twice (r : ℝ) (P : Polynomial ℝ) :
    gaussianDecayDeriv r (gaussianDecayDeriv r P) =
      P.derivative.derivative - Polynomial.C (2 * r) * P.derivative + Polynomial.C (r ^ 2) * P := by
  simp only [gaussianDecayDeriv, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add, Polynomial.C_mul, Polynomial.C_ofNat,
    Polynomial.C_pow]
  ring

/-- A nonpositive conductor slope and nonnegative quadratic coefficient
allow both curvature contributions to be dropped. -/
public theorem gaussian_mid_curv_le_decay {m : ℕ} {s β : ℝ} (hs : s ≤ 0) (hβ : 0 ≤ β)
    (r : Fin m → ℝ) (P : Fin m → Polynomial ℝ) (x : ℝ) :
    gaussianMidResidualCurv s β r P x ≤
      -gaussianDecaySum r (fun i ↦ gaussianDecayDeriv (r i) (gaussianDecayDeriv (r i) (P i)))
          x := by
  have h :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hs (by norm_num only : (0 : ℝ) ≤ 4)) (Real.exp_pos (x / 2)).le
  dsimp only [gaussianMidResidualCurv]
  linarith only [h, hβ]

end PseudoPrime.PrimeTestBounds.MillerRabin
