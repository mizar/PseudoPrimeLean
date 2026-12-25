/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCellIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Primitives for logarithmic moments of a histogram difference -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Squaring the continuous product at the square root controls the
logarithmic singularity on the positive half-line. -/
private theorem sqrt_log_sq {x : ℝ} (hx : 0 ≤ x) :
    4 * (Real.sqrt x * Real.log (Real.sqrt x)) ^ 2 = x * Real.log x ^ 2 := by
  rw [mul_pow, Real.sq_sqrt hx, Real.log_sqrt hx]
  ring

/-- The signed factor x makes the squared logarithm continuous even
at zero. Reflect the square-root formula to cover negative arguments. -/
private theorem continuous_log_sq_mul : Continuous fun x : ℝ ↦ x * Real.log x ^ 2 := by
  let f := fun x : ℝ ↦ 4 * (Real.sqrt x * Real.log (Real.sqrt x)) ^ 2
  have hc : Continuous f :=
    continuous_const.mul ((Real.continuous_mul_log.comp Real.continuous_sqrt).pow 2)
  have he : (fun x : ℝ ↦ x * Real.log x ^ 2) = fun x ↦ if 0 ≤ x then f x else -f (-x) := by
    funext x
    split
    · exact (sqrt_log_sq ‹0 ≤ x›).symm
    · unfold f
      rw [sqrt_log_sq (neg_nonneg.mpr (le_of_not_ge ‹¬0 ≤ x›)), Real.log_neg_eq_log, neg_mul,
        neg_neg]
  rw [he]
  apply Continuous.if_le hc (hc.comp continuous_id'.neg).neg continuous_const continuous_id'
  intro x hx
  change (0 : ℝ) = x at hx
  subst x
  change f 0 = -f (-0)
  norm_num only [f, Real.sqrt_zero, neg_zero, zero_mul, zero_pow, Nat.succ_ne_zero, mul_zero]

/-- First primitive of the negative logarithm or its square at scale 48.
The prefactor makes the value at the central knot zero. -/
private noncomputable def logFirst (sq : Bool) (x : ℝ) : ℝ :=
  let t := Real.log 48 - Real.log x + 1
  x * (if sq then t ^ 2 + 1 else t)

/-- A second integration gives the quadratic prefactor used in the
second differences of the logarithmic moments. -/
noncomputable def logSecond (sq : Bool) (x : ℝ) : ℝ :=
  let t := Real.log 48 - Real.log x + 3 / 2
  x ^ 2 / 2 * (if sq then t ^ 2 + 5 / 4 else t)

/-- Expand the shifted polynomials into continuous multiples of
x, x log x and x log² x. This covers both primitives at zero. -/
private theorem log_poly_cont (sq : Bool) (a b : ℝ) :
    Continuous fun x : ℝ ↦ x * (if sq then (a - Real.log x) ^ 2 + b else a - Real.log x) := by
  cases sq
  · convert (continuous_id'.mul (continuous_const (y := a))).sub Real.continuous_mul_log using 1
    funext x
    change x * (a - Real.log x) = x * a - x * Real.log x
    ring
  · have hc :=
      (continuous_id'.mul (continuous_const (y := a ^ 2 + b))).sub
        (Real.continuous_mul_log.mul (continuous_const (y := 2 * a)))
    convert hc.add continuous_log_sq_mul using 1
    funext x
    change
      x * ((a - Real.log x) ^ 2 + b) =
        x * (a ^ 2 + b) - x * Real.log x * (2 * a) + x * Real.log x ^ 2
    ring

/-- Continuity of the first primitive permits integration across zero. -/
private theorem log_first_cont (sq : Bool) : Continuous (logFirst sq) := by
  unfold logFirst
  simpa only [sub_add_eq_add_sub] using log_poly_cont sq (Real.log 48 + 1) 1

/-- The extra linear factor in the second primitive preserves continuity. -/
private theorem log_second_cont (sq : Bool) : Continuous (logSecond sq) := by
  have hc := log_poly_cont sq (Real.log 48 + 3 / 2) (5 / 4)
  convert (continuous_id'.div_const (2 : ℝ)).mul hc using 1
  funext x
  cases sq <;> simp only [Pi.mul_apply, logSecond, ite_true, Bool.false_eq_true, ite_false] <;> ring

/-- The first derivative identity is only needed off the diagonal.
The extra constant in the square cancels the product-rule term. -/
private theorem log_first_deriv (sq : Bool) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (logFirst sq) (if sq then Real.log (x / 48) ^ 2 else -Real.log (x / 48)) x := by
  have h := ((Real.hasDerivAt_log hx).const_sub (Real.log 48)).add_const 1
  rw [Real.log_div hx (by norm_num only)]
  cases sq
  · convert (hasDerivAt_id' x).mul h using 1
    · rfl
    simp only [Bool.false_eq_true, ite_false]
    linear_combination mul_inv_cancel₀ hx
  · convert (hasDerivAt_id' x).mul ((h.pow 2).add_const 1) using 1
    · rfl
    simp only [Pi.pow_apply, ite_true]
    linear_combination 2 * (Real.log 48 - Real.log x + 1) * mul_inv_cancel₀ hx

/-- Differentiate the quadratic primitive on either side of zero
to recover the continuous first primitive. -/
private theorem log_second_deriv (sq : Bool) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (logSecond sq) (logFirst sq x) x := by
  have h := ((Real.hasDerivAt_log hx).const_sub (Real.log 48)).add_const (3 / 2)
  have hp := ((hasDerivAt_id' x).pow 2).div_const 2
  cases sq
  · convert hp.mul h using 1
    · rfl
    simp only [Pi.pow_apply, logFirst, Bool.false_eq_true, ite_false]
    linear_combination x / 2 * mul_inv_cancel₀ hx
  · convert hp.mul ((h.pow 2).add_const (5 / 4)) using 1
    · rfl
    simp only [Pi.pow_apply, logFirst, ite_true]
    linear_combination x * (Real.log 48 - Real.log x + 3 / 2) * mul_inv_cancel₀ hx

/-- The logarithm is integrable by scaling. For its square use the
nonnegative derivative criterion on intervals with zero as an endpoint. -/
private theorem log_interval (sq : Bool) (b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ if sq then Real.log (x / 48) ^ 2 else -Real.log (x / 48))
      MeasureTheory.volume 0 b := by
  cases sq
  · apply (IntervalIntegrable.comp_mul_left_iff (c := 48) (by norm_num only)).mp
    simp only [Bool.false_eq_true, ite_false,
      mul_div_cancel_left₀ _ (by norm_num only : (48 : ℝ) ≠ 0)]
    exact intervalIntegral.intervalIntegrable_log'.neg
  · apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (log_first_cont true).continuousOn
    · intro x hx
      apply log_first_deriv true
      rcases le_total 0 b with h | h
      · rw [min_eq_left h] at hx
        exact hx.1.ne'
      · rw [max_eq_left h] at hx
        exact hx.2.ne
    · exact fun _ _ ↦ sq_nonneg _

/-- Split at the possible singularity before applying the fundamental
theorem on each side. This also treats reversed intervals. -/
private theorem log_primitive {f F : ℝ → ℝ} (hc : Continuous F)
    (hd : ∀ {x : ℝ}, x ≠ 0 → HasDerivAt F (f x) x)
    (hi : ∀ b, IntervalIntegrable f MeasureTheory.volume 0 b) (a b : ℝ) :
    (∫ x in a..b, f x) = F b - F a := by
  have h (u : ℝ) : (∫ x in (0 : ℝ)..u, f x) = F u - F 0 := by
    rcases le_total 0 u with hu | hu
    · exact
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hc.continuousOn
          (fun _ hx ↦ hd hx.1.ne') (hi u)
    · rw [intervalIntegral.integral_symm,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hc.continuousOn
          (fun _ hx ↦ hd hx.2.ne) (hi u).symm,
        neg_sub]
  rw [← intervalIntegral.integral_interval_sub_left (hi b) (hi a), h, h]
  ring

/-- The two unit-cell log moments equal second differences of the
quadratic primitives, including cells intersecting the diagonal. -/
theorem log_unit_square (sq : Bool) (t : ℝ) :
    (∫ u in (0 : ℝ)..1,
        ∫ v in (0 : ℝ)..1,
          if sq then Real.log ((t - u - v) / 48) ^ 2 else -Real.log ((t - u - v) / 48)) =
      logSecond sq t - 2 * logSecond sq (t - 1) + logSecond sq (t - 2) := by
  have hc := log_first_cont sq
  exact
    unit_square_sub t (log_primitive hc (log_first_deriv sq) (log_interval sq))
      (log_primitive (log_second_cont sq) (log_second_deriv sq) (fun b ↦ hc.intervalIntegrable 0 b))
      hc

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
