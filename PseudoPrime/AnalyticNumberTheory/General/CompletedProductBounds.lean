/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.General.EndpointRegularization
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PseudoPrime.AnalyticNumberTheory.General.ReflectedZeroCount

/-!
# Completed-product decomposition and local zero-count bounds

Separate the endpoint order, conductor, gamma factor, and arithmetic series
in the logarithmic derivative of a regularized completed function.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.General

/-- A nonzero complex base q contributes log(q)/2 to the logarithmic derivative
of q^(s/2). Differentiate the exponential power and cancel its nonzero value.
This separates the conductor term of a completed L-function. -/
theorem logDeriv_conductorPower {q : ℂ} (hq : q ≠ 0) (s : ℂ) :
    logDeriv (fun z ↦ q ^ (z / 2)) s = Complex.log q / 2 := by
  have hd := ((hasDerivAt_id' s).div_const 2).const_cpow (c := q) (Or.inl hq)
  have hp : q ^ (s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
  rw [logDeriv_apply, hd.deriv]
  calc
    _ = (q ^ (s / 2) * (Complex.log q / 2)) / q ^ (s / 2) := by
      congr 1; ring
    _ = _ := mul_div_cancel_left₀ _ hp

/-- At a point where G and L are differentiable and nonzero, the completion
q^(s/2)*G(s)*L(s) has logarithmic derivative log(q)/2+G'/G+L'/L for q nonzero.
Apply the product rule twice and the conductor-power identity. This gives
the factor decomposition used in the explicit formula. -/
theorem logDeriv_completedProduct {q : ℂ} (hq : q ≠ 0) {G L : ℂ → ℂ} {s : ℂ} (hG : G s ≠ 0)
    (hL : L s ≠ 0) (hdG : DifferentiableAt ℂ G s) (hdL : DifferentiableAt ℂ L s) :
    logDeriv (fun z ↦ q ^ (z / 2) * G z * L z) s =
      Complex.log q / 2 + logDeriv G s + logDeriv L s := by
  have hp : q ^ (s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
  have hd := ((hasDerivAt_id' s).div_const 2).const_cpow (c := q) (Or.inl hq)
  rw [logDeriv_fun_mul (f := fun z ↦ q ^ (z / 2) * G z) (g := L) s (mul_ne_zero hp hG) hL
      (hd.differentiableAt.mul hdG) hdL,
    logDeriv_fun_mul (f := fun z ↦ q ^ (z / 2)) (g := G) s hp hG hd.differentiableAt hdG,
    logDeriv_conductorPower hq]

/-- Away from zero and one, the regularized completion with integer order k
has logarithmic derivative k*(1/s+1/(s-1))+log(q)/2+G'/G+L'/L.
Require the regularization identity only off the endpoints and differentiable
nonzero factors at the evaluation point. The endpoint and completion product
rules give the decomposition for subsequent estimates. -/
theorem logDeriv_regularizedCompletion {F G L : ℂ → ℂ} {q : ℂ} (hq : q ≠ 0) (k : ℤ)
    (hreg : ∀ z, z ≠ 0 → z ≠ 1 → F z = (z * (1 - z)) ^ k * (q ^ (z / 2) * G z * L z)) {s : ℂ}
    (hs : s ≠ 0) (h1 : s ≠ 1) (hG : G s ≠ 0) (hL : L s ≠ 0) (hdG : DifferentiableAt ℂ G s)
    (hdL : DifferentiableAt ℂ L s) :
    logDeriv F s =
      (k : ℂ) * (1 / s + 1 / (s - 1)) + Complex.log q / 2 + logDeriv G s + logDeriv L s := by
  have hp : q ^ (s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
  have hd := ((hasDerivAt_id' s).div_const 2).const_cpow (c := q) (Or.inl hq)
  rw [logDeriv_eq_of_endpointRegularization k hreg hs h1,
    logDeriv_endpointRegularization (L := fun z ↦ q ^ (z / 2) * G z * L z) k hs h1
      (mul_ne_zero (mul_ne_zero hp hG) hL) ((hd.differentiableAt.mul hdG).mul hdL),
    logDeriv_completedProduct hq hG hL hdG hdL]
  ring

/-- On Re s>=2, the integer endpoint correction has norm at most 2*abs(k).
Both s and s-1 have norm at least one, so their reciprocal norms are at most
one. The triangle inequality then controls their sum. This gives a height
independent endpoint contribution to the local zero count. -/
theorem norm_endpointLogDeriv_le (k : ℤ) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖(k : ℂ) * (1 / s + 1 / (s - 1))‖ ≤ 2 * |(k : ℝ)| := by
  have hn : 1 ≤ ‖s‖ := (by linarith only [hs] : (1 : ℝ) ≤ s.re).trans (Complex.re_le_norm s)
  have ht : 1 ≤ ‖s - 1‖ := by
    have hh := Complex.re_le_norm (s - 1)
    rw [Complex.sub_re, Complex.one_re] at hh
    linarith only [hs, hh]
  have hsn : 0 < ‖s‖ := zero_lt_one.trans_le hn
  have htn : 0 < ‖s - 1‖ := zero_lt_one.trans_le ht
  have hb : ‖1 / s + 1 / (s - 1)‖ ≤ 2 := by
    have htri := norm_add_le (1 / s) (1 / (s - 1))
    simp only [one_div, norm_inv] at htri
    have hsi := (inv_le_one₀ hsn).mpr hn
    have hti := (inv_le_one₀ htn).mpr ht
    simp only [one_div]
    linarith only [htri, hsi, hti]
  rw [norm_mul, Complex.norm_intCast]
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq (mul_comm _ _)

end PseudoPrime.AnalyticNumberTheory.General
