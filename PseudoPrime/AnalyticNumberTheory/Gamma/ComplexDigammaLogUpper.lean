/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.UniformDigamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Upper bound on the real part of the digamma function -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- For 0<a≤b the increase in log is at most half the difference
of the two ratios. Apply u≤sinh u at u=log(b/a). This will be
used on the squared norms of consecutive digamma arguments. -/
private theorem digamma_log_ratio {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    Real.log b - Real.log a ≤ (b / a - a / b) / 2 := by
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg ((one_le_div ha).mpr hb))
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos (ha.trans_le hb) ha), inv_div,
    Real.log_div (ha.trans_le hb).ne' ha.ne'] at h
  exact h

/-- For positive a and D=‖z‖², bound the real logarithmic
increment from z to z+1 after removing Re(1/z). The rational
upper bound telescopes without using a complex remainder term. -/
private theorem digamma_log_step {a D : ℝ} (ha : 0 < a) (hd : 0 < D) :
    (Real.log (D + (2 * a + 1)) - Real.log D) / 2 - a / D ≤
      (2 * (a + 1) - 1) / (4 * (D + (2 * a + 1))) - (2 * a - 1) / (4 * D) := by
  let B := D + (2 * a + 1)
  have hb : D ≤ B := le_add_of_nonneg_right (by linarith only [ha])
  have he := digamma_log_ratio hd hb
  have ht : 0 < B := hd.trans_le hb
  have he₁ : B / D = 1 + (2 * a + 1) / D := by
    dsimp only [B]
    rw [add_div, div_self hd.ne']
  have he₂ : D / B = 1 - (2 * a + 1) / B := by
    rw [eq_sub_iff_add_eq, ← add_div]
    exact div_self ht.ne'
  rw [he₁, he₂] at he
  change (Real.log B - Real.log D) / 2 - a / D ≤ (2 * (a + 1) - 1) / (4 * B) - (2 * a - 1) / (4 * D)
  simp only [div_eq_mul_inv, mul_inv_rev] at he ⊢
  linarith only [he]

/-- For z in the right half-plane take the endpoint term
(2 Re z−1)/(4‖z‖²). Its adjacent differences majorize the
real errors in the digamma series, and it tends to zero. -/
noncomputable def digammaCorrection (z : ℂ) : ℝ :=
  (2 * z.re - 1) / (4 * Complex.normSq z)

/-- On Re z≥1/2 the endpoint term lies between zero and the
inverse real part. This suffices to discard both endpoints
when only an upper bound by the real logarithm is needed. -/
theorem digammaCorrection_bounds {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    0 ≤ digammaCorrection z ∧ digammaCorrection z ≤ z.re⁻¹ := by
  have hp : 0 < z.re := by linarith only [hz]
  have hd : 0 < Complex.normSq z := by
    rw [Complex.normSq_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos hp hp) (mul_self_nonneg _)
  have hd' := mul_pos (by norm_num only : (0 : ℝ) < 4) hd
  unfold digammaCorrection
  refine ⟨div_nonneg (by linarith only [hz]) hd'.le, ?_⟩
  rw [← one_div, div_le_div_iff₀ hd' hp, Complex.normSq_apply]
  nlinarith only [hp, sq_nonneg z.re, sq_nonneg z.im]

/-- Write log of the complex norm as half the log of the norm
square. This also holds at zero with the total real logarithm. -/
private theorem digamma_log_norm (z : ℂ) : Real.log ‖z‖ = Real.log (Complex.normSq z) / 2 := by
  rw [Complex.normSq_eq_norm_sq, Real.log_pow, Nat.cast_ofNat]
  ring

/-- The real error of the logarithmic increment at z is bounded
by the change in the endpoint term. Apply the ratio inequality to
the squared norms, which increase along the positive real direction. -/
private theorem digamma_correction_step {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    (Complex.log (z + 1) - Complex.log z - 1 / z).re ≤
      digammaCorrection (z + 1) - digammaCorrection z := by
  have hp : 0 < z.re := by linarith only [hz]
  have hd : 0 < Complex.normSq z := by
    rw [Complex.normSq_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos hp hp) (mul_self_nonneg _)
  have he : Complex.normSq (z + 1) = Complex.normSq z + (2 * z.re + 1) := by
    rw [Complex.normSq_add, map_one, map_one, mul_one]
    ring
  rw [Complex.sub_re, Complex.sub_re, Complex.log_re, Complex.log_re, digamma_log_norm,
    digamma_log_norm, ← sub_div, one_div, Complex.inv_re, digammaCorrection, digammaCorrection,
    Complex.add_re, Complex.one_re, he]
  exact digamma_log_step hp hd

/-- Summing the corrections up to N leaves an initial correction
and an endpoint bounded by the inverse of the shifted real part.
Use telescoping before taking the limit. -/
private theorem digamma_error_finite {z : ℂ} (hz : 1 / 2 ≤ z.re) (N : ℕ) :
    ∑ k ∈ Finset.range N, (digammaLogError z k).re ≤ (z.re + N)⁻¹ - digammaCorrection z := by
  have h (n : ℕ) : 1 / 2 ≤ (z + n).re := by
    rw [Complex.add_re, Complex.natCast_re]
    exact hz.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have ht := Finset.sum_le_sum (s := Finset.range N) (fun k _ ↦ digamma_correction_step (h k))
  have he := Finset.sum_range_sub (fun k : ℕ ↦ digammaCorrection (z + k)) N
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at he
  rw [he] at ht
  have hn := (digammaCorrection_bounds (h N)).2
  rw [Complex.add_re, Complex.natCast_re] at hn
  exact ht.trans (sub_le_sub hn le_rfl)

/-- For Re z ≥ 1/2, the real digamma value is at most log of
the norm minus (2 Re z - 1)/(4‖z‖²). Sum the increment inequality
and keep the initial correction when the last one tends to zero. -/
theorem re_digamma_le_log_sub {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    (Complex.digamma z).re ≤ Real.log ‖z‖ - digammaCorrection z := by
  have hs := summable_digammaLogError hz
  have hl := (Complex.hasSum_re hs.hasSum).tendsto_sum_nat
  have hr : Filter.Tendsto (fun n : ℕ ↦ (z.re + n)⁻¹) Filter.atTop (nhds 0) :=
    ((tendsto_const_nhds (x := z.re)).add_atTop tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have he :=
    le_of_tendsto_of_tendsto hl (hr.sub_const (digammaCorrection z))
      (Filter.Eventually.of_forall (digamma_error_finite hz))
  rw [← digamma_sub_log_eq_tsum_digammaLogError hz, Complex.sub_re, Complex.log_re] at he
  linarith only [he]

/-- On the half-plane Re z ≥ 1/2 the real part of digamma is at
most the logarithm of the norm. Drop the nonnegative correction
to obtain the form used in the xi mass estimate. -/
theorem re_digamma_le_log {z : ℂ} (hz : 1 / 2 ≤ z.re) : (Complex.digamma z).re ≤ Real.log ‖z‖ := by
  exact (re_digamma_le_log_sub hz).trans (sub_le_self _ (digammaCorrection_bounds hz).1)

end PseudoPrime.AnalyticNumberTheory.Gamma
