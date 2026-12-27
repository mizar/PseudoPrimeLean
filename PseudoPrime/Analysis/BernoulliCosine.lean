/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.CosineFirstMoment
public import PseudoPrime.Analysis.BernoulliProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cosine quadrature for finite Bernoulli products -/

@[expose] public section

namespace PseudoPrime.Analysis

variable {ι : Type*}

/-- The cosine rule is linear even when n is zero. Expand the finite
sum to move both scalar factors outside. -/
theorem cosineRule_add_mul (n : ℕ) (a b : ℝ) (f g : ℝ → ℝ) :
    cosineRule n (fun θ => a * f θ + b * g θ) = a * cosineRule n f + b * cosineRule n g := by
  simp only [cosineRule, add_div, Finset.sum_add_distrib, ← mul_div_assoc, Finset.mul_sum]

/-- The normalized sample cannot exceed the input frequency. Above
the exact range compare with the mode 2n and below use exactness. -/
theorem cosineSample_div_le {n : ℕ} (hn : 0 < n) (m : ℕ) : cosineSample n m / n ≤ (m : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  rcases le_total m (2 * n) with hm | hm
  · exact (cosineSample_exact hn hm).le
  · exact
      (cosineSample_le_top hn m).trans
        ((cosineSample_exact hn le_rfl).le.trans
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Nat.cast_nonneg n)))

/-- Each excess j + 1 is bounded by z to the power j for z ≥ 2.
Compare with the corresponding elementary power of two. -/
private theorem cosine_excess_pow {z : ℝ} (hz : 2 ≤ z) (j : ℕ) : 1 + (j : ℝ) ≤ z ^ j := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := j)))
  rw [Nat.cast_succ, Nat.cast_pow, Nat.cast_two, add_comm] at h
  exact h.trans (pow_le_pow_left₀ zero_le_two hz j)

/-- For radius z at least two the positive part of m - 2n is
bounded by z to the power m - 2n - 1. Clear the negative power
to include every m without a division. -/
private theorem cosine_excess_scale (n m : ℕ) {z : ℝ} (hz : 2 ≤ z) :
    max ((m : ℝ) - 2 * n) 0 * z ^ (2 * n + 1) ≤ z ^ m := by
  have h0 := zero_le_two.trans hz
  rcases le_or_gt m (2 * n) with hm | hm
  · have hl := Nat.cast_le (α := ℝ) |>.mpr hm
    rw [Nat.cast_mul, Nat.cast_two] at hl
    rw [max_eq_right (sub_nonpos.mpr hl), zero_mul]
    exact pow_nonneg h0 _
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hm)
    rw [Nat.cast_add, Nat.cast_succ, Nat.cast_mul, Nat.cast_two, pow_add z (2 * n + 1) j, mul_comm]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (pow_nonneg h0 j)) (pow_nonneg h0 _)
    linarith only [cosine_excess_pow hz j]

/-- The deficit for a pure cosine mode is nonnegative and its
exponentially rescaled value is at most twice the radial monomial.
This gives the base case of the product induction. -/
theorem cosineSample_radial {n : ℕ} (hn : 0 < n) (m : ℕ) {z : ℝ} (hz : 2 ≤ z) :
    0 ≤ (m : ℝ) - cosineSample n m / n ∧
      ((m : ℝ) - cosineSample n m / n) * z ^ (2 * n + 1) ≤ 2 * z ^ m := by
  have hc := (le_abs_self _).trans (cosineRule_mode_error hn m)
  refine ⟨sub_nonneg.mpr (cosineSample_div_le hn m), ?_⟩
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_le_two.trans hz) _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (cosine_excess_scale n m hz) zero_le_two

/-- A real angular signal for an analytic function P, shifted by an
integer mode m. At m = 0 it measures the deficit of the real part of
P on the unit circle. -/
noncomputable def cosineDefect (m : ℕ) (P : ℂ → ℂ) (θ : ℝ) : ℝ :=
  1 - (Complex.exp (θ * Complex.I) ^ m * P (Complex.exp (θ * Complex.I))).re

/-- At zero shift the signal only involves the real part of the value
on the unit circle, since the zeroth power is one. -/
theorem cosineDefect_zero (P : ℂ → ℂ) :
    cosineDefect 0 P = fun θ : ℝ => 1 - (P (Complex.exp (θ * Complex.I))).re := by
  funext θ
  rw [cosineDefect, pow_zero, one_mul]

/-- The signal of the constant one function is the pure mode
1 - cos(mθ) by the real part formula for the complex exponential. -/
private theorem cosineDefect_one (m : ℕ) :
    cosineDefect m (fun _ => 1) = fun θ => 1 - Real.cos (m * θ) := by
  funext θ
  rw [cosineDefect, mul_one, ← Complex.exp_natCast_mul, ← mul_assoc, ← Complex.ofReal_natCast, ←
    Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Multiplication by a Bernoulli factor mixes consecutive powers.
Expand it as a real affine function of the complex argument. -/
private theorem bernoulli_power (m : ℕ) (p : ℝ) (z w : ℂ) :
    z ^ m * (bernoulliFactor p z * w) =
      ((1 - p : ℝ) : ℂ) * (z ^ m * w) + (p : ℂ) * (z ^ (m + 1) * w) := by
  rw [bernoulliFactor_eq, pow_succ]
  ring

/-- A Bernoulli factor acts by the same affine combination on the
shifted real signals. The coefficients sum to one. -/
private theorem cosineDefect_mul (m : ℕ) (p : ℝ) (P : ℂ → ℂ) :
    cosineDefect m (fun z => bernoulliFactor p z * P z) = fun θ =>
      (1 - p) * cosineDefect m P θ + p * cosineDefect (m + 1) P θ := by
  funext θ
  rw [cosineDefect, bernoulli_power, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    cosineDefect, cosineDefect]
  ring

/-- At nonnegative real radius z the norm of a Bernoulli factor
with weight in [0,1] is the convex combination of 1 and z. -/
private theorem norm_bernoulliFactor_real {p z : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hz : 0 ≤ z) :
    ‖bernoulliFactor p (z : ℂ)‖ = 1 - p + p * z := by
  rw [bernoulliFactor_eq, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  exact Complex.norm_of_nonneg (add_nonneg (sub_nonneg.mpr h1) (mul_nonneg h0 hz))

/-- Shifted first moment minus the quadrature for a product P of
total parameter mass M. The shift allows induction at adjacent modes. -/
private noncomputable def momentDeficit (n m : ℕ) (M : ℝ) (P : ℂ → ℂ) : ℝ :=
  (m : ℝ) + M - cosineRule n (cosineDefect m P)

/-- Adjoining one factor averages two neighboring deficits since
both the first moment and the quadrature follow this recurrence. -/
private theorem momentDeficit_mul (n m : ℕ) (p M : ℝ) (P : ℂ → ℂ) :
    momentDeficit n m (p + M) (fun z => bernoulliFactor p z * P z) =
      (1 - p) * momentDeficit n m M P + p * momentDeficit n (m + 1) M P := by
  rw [momentDeficit, cosineDefect_mul, cosineRule_add_mul, momentDeficit, momentDeficit,
    Nat.cast_succ]
  ring

/-- The bounds for adjacent modes give the radial bound for the
enlarged product. Distribute the nonnegative weights before combining
the two powers of z. -/
private theorem momentDeficit_step {n m : ℕ} {p z M : ℝ} {P : ℂ → ℂ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hz : 2 ≤ z)
    (h :
      ∀ j,
        0 ≤ momentDeficit n j M P ∧ momentDeficit n j M P * z ^ (2 * n + 1) ≤ 2 * z ^ j * ‖P z‖) :
    0 ≤ momentDeficit n m (p + M) (fun w => bernoulliFactor p w * P w) ∧
      momentDeficit n m (p + M) (fun w => bernoulliFactor p w * P w) * z ^ (2 * n + 1) ≤
        2 * z ^ m * ‖bernoulliFactor p z * P z‖ := by
  have hq := sub_nonneg.mpr h1
  rw [momentDeficit_mul, add_mul, mul_assoc, mul_assoc p, norm_mul,
    norm_bernoulliFactor_real h0 h1 (zero_le_two.trans hz)]
  refine ⟨add_nonneg (mul_nonneg hq (h m).1) (mul_nonneg h0 (h (m + 1)).1), ?_⟩
  refine
    (add_le_add (mul_le_mul_of_nonneg_left (h m).2 hq)
          (mul_le_mul_of_nonneg_left (h (m + 1)).2 h0)).trans_eq
      ?_
  rw [pow_succ]
  ring

/-- The shifted deficit for a finite product with parameters in
[0,1] is nonnegative. After scaling by z^(2n+1) it is bounded by
twice the shifted product at z ≥ 2. Induct on factors using all modes
together without forming any coefficient array. -/
private theorem momentDeficit_finset {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 2 ≤ z) {p : ι → ℝ}
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (s : Finset ι) :
    ∀ m,
      0 ≤ momentDeficit n m (∑ i ∈ s, p i) (fun w => ∏ i ∈ s, bernoulliFactor (p i) w) ∧
        momentDeficit n m (∑ i ∈ s, p i) (fun w => ∏ i ∈ s, bernoulliFactor (p i) w) *
            z ^ (2 * n + 1) ≤
          2 * z ^ m * ‖∏ i ∈ s, bernoulliFactor (p i) z‖ := by
  classical
    induction s using Finset.induction_on with
  | empty =>
    intro m
    simp only [Finset.sum_empty, Finset.prod_empty, momentDeficit, add_zero, cosineDefect_one,
      norm_one, mul_one]
    exact cosineSample_radial hn m hz
  | @insert i s hi ih =>
    intro m
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact momentDeficit_step (h0 i) (h1 i) hz ih

/-- For a finite Bernoulli product the rule underestimates the sum
of the parameters by at most 2 times its value at z divided by z^(2n+1).
Take the zero shift of the induction bound and retain the cleared
denominator for the passage to the limit. -/
theorem cosineRule_finset_bound {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 2 ≤ z) {p : ι → ℝ}
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (s : Finset ι) :
    let Q :=
      cosineRule n (fun θ => 1 - (∏ i ∈ s, bernoulliFactor (p i) (Complex.exp (θ * Complex.I))).re)
    0 ≤ (∑ i ∈ s, p i) - Q ∧
      ((∑ i ∈ s, p i) - Q) * z ^ (2 * n + 1) ≤ 2 * ‖∏ i ∈ s, bernoulliFactor (p i) z‖ := by
  simpa only [momentDeficit, Nat.cast_zero, zero_add, cosineDefect_zero, pow_zero, mul_one] using
    momentDeficit_finset hn hz h0 h1 s 0

end PseudoPrime.Analysis
