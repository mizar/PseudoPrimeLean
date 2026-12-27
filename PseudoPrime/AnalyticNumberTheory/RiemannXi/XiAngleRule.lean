/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.XiRatioProduct
public import PseudoPrime.Analysis.BernoulliMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite angular recovery of the Poisson mass from xi values -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- The angular signal at displacement a and height t is one minus
the real part of the xi ratio at exp(iθ/2). For a positive offset it
takes values in [0,2] under RH and needs no zero data to evaluate. -/
noncomputable def xiAngle (a t θ : ℝ) : ℝ :=
  1 - (xiRatio a t (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I))).re

/-- The square of the half-angle exponential is the full exponential.
This ensures consistent arguments for the product and the cosine rule. -/
private theorem circle_half_sq (θ : ℝ) :
    Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) ^ 2 = Complex.exp (θ * Complex.I) := by
  rw [sq, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_halves]

/-- The angular signal under RH is the deficit of the real part
of the Bernoulli product at the usual unit-circle parameter. -/
theorem xiAngle_eq_product (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    xiAngle a t = fun θ : ℝ =>
      1 - (Analysis.bernoulliProduct (poissonParam a t) (Complex.exp (θ * Complex.I))).re := by
  funext θ
  rw [xiAngle, xiRatio_eq_product hRH ha, circle_half_sq]

/-- For a positive a under RH the ratio has norm at most one, so
the signal at every height and angle lies between zero and two. -/
theorem xiAngle_mem (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (t θ : ℝ) :
    xiAngle a t θ ∈ Set.Icc (0 : ℝ) 2 := by
  have hl :=
    (Complex.abs_re_le_norm _).trans
      (norm_xiRatio_le_one hRH ha t (Complex.norm_exp_ofReal_mul_I (θ / 2)).le)
  rw [xiAngle, Set.mem_Icc]
  exact ⟨sub_nonneg.mpr (abs_le.mp hl).2, by linarith only [(abs_le.mp hl).1]⟩

/-- Under RH the n-node rule never overshoots the Poisson mass.
Use the nonnegative deficit bound for the product at radius two. -/
theorem xiAngle_rule_le (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n)
    (t : ℝ) : Analysis.cosineRule n (xiAngle a t) ≤ poissonMass a t := by
  rw [xiAngle_eq_product hRH ha]
  exact
    sub_nonneg.mp
      (Analysis.bernoulli_cosine_error hn le_rfl (poissonParam_nonneg _ _)
          (poissonParam_le_one ha t) (hasSum_poissonParam hRH ha t)).1

/-- At a real scale k with k² ≥ 2 the norm of the xi ratio bounds
the sampling error. Take the minimum with the Poisson mass itself
so that the bound also covers unusually large ratios. -/
theorem xiAngle_error_ratio (hRH : RiemannHypothesis) {a k : ℝ} (ha : 0 < a) (hk : 2 ≤ k ^ 2)
    {n : ℕ} (hn : 0 < n) (t : ℝ) :
    |poissonMass a t - Analysis.cosineRule n (xiAngle a t)| ≤
      min (poissonMass a t) (2 * ‖xiRatio a t k‖ / (k ^ 2) ^ (2 * n + 1)) := by
  rw [xiAngle_eq_product hRH ha, xiRatio_eq_product hRH ha, ← Complex.ofReal_pow]
  exact
    Analysis.bernoulli_cosine_abs_le hn hk (poissonParam_nonneg _ _) (poissonParam_le_one ha t)
      (hasSum_poissonParam hRH ha t)

/-- At real scale k ≥ 1 the norm of the ratio is at most
exp(2M log k) where M is the Poisson mass at displacement ak.
Write the quotient as an exponential of a log increment and bound
it by the derivative at the right endpoint. -/
theorem norm_xiRatio_real_le (hRH : RiemannHypothesis) {a k : ℝ} (ha : 0 < a) (hk : 1 ≤ k) (t : ℝ) :
    ‖xiRatio a t k‖ ≤ Real.exp (2 * poissonMass (a * k) t * Real.log k) := by
  have hk0 := zero_lt_one.trans_le hk
  have hl := logXiSquare_sub_le hRH t (Real.log_le_log ha (le_mul_of_one_le_right ha.le hk))
  rw [Real.exp_log (mul_pos ha hk0), Real.log_mul ha.ne' hk0.ne', add_sub_cancel_left] at hl
  have ht := Real.exp_le_exp.mpr hl
  rw [Real.exp_sub, ← Real.log_mul ha.ne' hk0.ne', exp_logXiSquare hRH (mul_pos ha hk0),
    exp_logXiSquare hRH ha] at ht
  rw [xiRatio_real, Complex.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact ht

/-- Express the radial power in the rule as an exponential. This
keeps the final margin a real parameter, with no rounding of masses. -/
private theorem radial_power_exp {k : ℝ} (hk : 0 < k) (n : ℕ) :
    (k ^ 2) ^ (2 * n + 1) = Real.exp ((4 * (n : ℝ) + 2) * Real.log k) := by
  rw [← pow_mul, ← Real.exp_log hk, ← Real.exp_natCast_mul, Real.log_exp, Nat.cast_mul,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_two]
  exact congrArg Real.exp (by ring)

/-- If the radial exponent exceeds twice the terminal mass by q,
the quadrature error is at most 2 exp(-q log k). This comparison
is purely scalar and will be applied with q proportional to n. -/
private theorem radial_error_le {k M q : ℝ} {n : ℕ} (hk : 1 ≤ k)
    (hq : 2 * M + q ≤ 4 * (n : ℝ) + 2) :
    2 * Real.exp (2 * M * Real.log k) / (k ^ 2) ^ (2 * n + 1) ≤ 2 * Real.exp (-q * Real.log k) := by
  rw [radial_power_exp (zero_lt_one.trans_le hk), mul_div_assoc, ← Real.exp_sub, ← sub_mul]
  exact
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith only [hq]) (Real.log_nonneg hk)))
      zero_le_two

/-- For positive displacement a under RH and a scale k ≥ 1 with
k² ≥ 2, a margin q ≤ 4n + 2 - 2M at displacement ak gives absolute
error at most 2 exp(-q log k) at the original displacement. No
information about the distribution of individual zeros is required. -/
theorem xiAngle_error_le (hRH : RiemannHypothesis) {a k q : ℝ} (ha : 0 < a) (hk : 1 ≤ k)
    (hk2 : 2 ≤ k ^ 2) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (hq : 2 * poissonMass (a * k) t + q ≤ 4 * (n : ℝ) + 2) :
    |poissonMass a t - Analysis.cosineRule n (xiAngle a t)| ≤ 2 * Real.exp (-q * Real.log k) := by
  refine (xiAngle_error_ratio hRH ha hk2 hn t).trans ((min_le_right _ _).trans ?_)
  refine
    le_trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_xiRatio_real_le hRH ha hk t) zero_le_two)
        (pow_nonneg (sq_nonneg _) _))
      ?_
  exact radial_error_le hk hq

/-- The absolute error at any height is at most the mass at any
larger displacement b. This bound covers the part where radial
growth may be too large for the exponential comparison. -/
theorem xiAngle_error_mass (hRH : RiemannHypothesis) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {n : ℕ}
    (hn : 0 < n) (t : ℝ) :
    |poissonMass a t - Analysis.cosineRule n (xiAngle a t)| ≤ poissonMass b t := by
  rw [abs_of_nonneg (sub_nonneg.mpr (xiAngle_rule_le hRH ha hn t))]
  exact
    (sub_le_self _ (Analysis.cosineRule_nonneg n (fun θ => (xiAngle_mem hRH ha t θ).1))).trans
      (poissonMass_mono hRH ha hab t)

/-- For k ≥ 2 and n = 2k, whenever the mass at displacement ak is
at most 7k/2, the error is at most 2/k^(k+2). This gives an integer
power bound with no real-valued exponent to evaluate. -/
theorem xiAngle_error_pow (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k)
    {t : ℝ} (hm : poissonMass (a * k) t ≤ 7 * k / 2) :
    |poissonMass a t - Analysis.cosineRule (2 * k) (xiAngle a t)| ≤ 2 / (k : ℝ) ^ (k + 2) := by
  have hr : (2 : ℝ) ≤ k := by simpa only [Nat.cast_two] using (Nat.cast_le (α := ℝ)).mpr hk
  have hs : (2 : ℝ) ≤ (k : ℝ) ^ 2 := by
    exact le_trans (by norm_num only : (2 : ℝ) ≤ 2 ^ 2) (pow_le_pow_left₀ zero_le_two hr 2)
  have hn : 0 < 2 * k := Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide) hk)
  have he : 2 / (k : ℝ) ^ (k + 2) = 2 * Real.exp (-((k + 2 : ℕ) : ℝ) * Real.log k) := by
    rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (zero_lt_two.trans_le hr),
      div_eq_mul_inv]
  rw [he]
  refine xiAngle_error_le hRH ha (one_le_two.trans hr) hs hn ?_
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_two]
  linarith only [hm]

end PseudoPrime.AnalyticNumberTheory.RiemannXi
