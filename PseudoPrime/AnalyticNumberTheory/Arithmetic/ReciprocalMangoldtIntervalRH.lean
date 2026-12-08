/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiLeeNosal
import PseudoPrime.AnalyticNumberTheory.Arithmetic.WeightedAbelInterval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Short reciprocal Mangoldt intervals under RH -/

public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

private theorem exp_half_lower : (85000 : ℝ) ≤ Real.exp (23 / 2) := by
  have h11 : (57000 : ℝ) ≤ Real.exp 11 := by
    calc
      _ ≤ (2.718 : ℝ) ^ 11 := by norm_num only
      _ ≤ Real.exp 1 ^ 11 :=
        pow_le_pow_left₀ (by norm_num only) (by linarith only [Real.exp_one_gt_d9]) 11
      _ = Real.exp ((11 : ℕ) * (1 : ℝ)) := (Real.exp_natCast_mul 11 1).symm
      _ = _ := congrArg Real.exp (by norm_num only)
  have hhalf : (1.5 : ℝ) ≤ Real.exp (1 / 2) := by linarith only [Real.add_one_le_exp (1 / 2 : ℝ)]
  calc
    _ ≤ (57000 : ℝ) * 1.5 := by norm_num only
    _ ≤ Real.exp 11 * Real.exp (1 / 2) :=
      mul_le_mul h11 hhalf (by norm_num only) (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      norm_num only

private theorem log_sq_damped_le {s : ℝ} (hs : 23 ≤ s) :
    s ^ 2 * Real.exp (-s / 2) ≤ (23 : ℝ) ^ 2 * Real.exp (-23 / 2) := by
  have h₁ : s ≤ 23 * (1 + (s - 23) / 4) := by linarith only [hs]
  have h₂ : 23 * (1 + (s - 23) / 4) ≤ 23 * Real.exp ((s - 23) / 4) := by
    have he :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((s - 23) / 4))
        (by norm_num only : (0 : ℝ) ≤ 23)
    linarith only [he]
  have hs₀ := (by norm_num only : (0 : ℝ) ≤ 23).trans hs
  calc
    _ ≤ (23 * Real.exp ((s - 23) / 4)) ^ 2 * Real.exp (-s / 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs₀ (h₁.trans h₂) 2) (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      ring

private theorem reciprocal_psi_error_le (hRH : RiemannHypothesis) {t : ℝ} (ht : 0 < t)
    (hs : 23 ≤ Real.log t) : |Chebyshev.psi t - t| / t ≤ 0.00026 := by
  let s := Real.log t
  have h23 : (101 : ℝ) ≤ Real.exp 23 := by
    calc
      _ ≤ (85000 : ℝ) ^ 2 := by norm_num only
      _ ≤ Real.exp (23 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num only) exp_half_lower 2
      _ = Real.exp ((2 : ℕ) * (23 / 2 : ℝ)) := (Real.exp_natCast_mul 2 _).symm
      _ = _ := congrArg Real.exp (by norm_num only)
  have ht101 := (h23.trans (Real.exp_le_exp.mpr hs)).trans_eq (Real.exp_log ht)
  have hψ := psi_lee_nosal_of_RH hRH ht101
  have hs₀ : 0 ≤ s := (by norm_num only : (0 : ℝ) ≤ 23).trans hs
  have hlog : 0 ≤ Real.log s := Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 23).trans hs)
  have he : (Real.sqrt t)⁻¹ = Real.exp (-s / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, ← Real.exp_neg]
    congr 1
    dsimp only [s]
    ring
  have hE : Real.exp (-23 / 2 : ℝ) ≤ 1 / 85000 := by
    rw [neg_div, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num only) exp_half_lower
  have hπ : (24 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_three]
  have hscaled : s * (s - Real.log s) * Real.exp (-s / 2) ≤ 529 / 85000 := by
    have hm : s * (s - Real.log s) ≤ s ^ 2 := by nlinarith only [mul_nonneg hs₀ hlog]
    calc
      _ ≤ s ^ 2 * Real.exp (-s / 2) := mul_le_mul_of_nonneg_right hm (Real.exp_nonneg _)
      _ ≤ _ :=
        (log_sq_damped_le hs).trans
          ((mul_le_mul_of_nonneg_left hE (by norm_num only)).trans_eq (by norm_num only))
  calc
    _ = (|Chebyshev.psi t - t| / Real.sqrt t) * (Real.sqrt t)⁻¹ := by
      rw [← div_eq_mul_inv, div_div, Real.mul_self_sqrt ht.le]
    _ ≤ ((s * (s - Real.log s)) / (8 * Real.pi)) * (Real.sqrt t)⁻¹ :=
      mul_le_mul_of_nonneg_right hψ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (s * (s - Real.log s) * Real.exp (-s / 2)) / (8 * Real.pi) := by rw [he, div_mul_eq_mul_div]
    _ ≤ 0.00026 := by
      apply (div_le_iff₀ ((by norm_num only : (0 : ℝ) < 24).trans_le hπ)).mpr
      linarith only [hscaled, hπ]

private theorem reciprocal_deriv_integrable {a b : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (deriv (fun t : ℝ ↦ t⁻¹)) (Set.Icc a b) := by
  have hc : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Set.Icc a b) :=
    ((continuous_pow (M := ℝ) 2).continuousOn.inv₀
        (fun t ht ↦ pow_ne_zero 2 (ha.trans_le (Set.mem_Icc.mp ht).1).ne')).neg
  exact
    hc.integrableOn_Icc.congr_fun (fun t ht ↦ ((hasDerivAt_inv (ha.trans_le ht.1).ne').deriv).symm)
      measurableSet_Icc

private theorem reciprocal_error_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (Chebyshev.psi t - t) * deriv (fun t : ℝ ↦ t⁻¹) t)
      MeasureTheory.volume a b := by
  have hi := reciprocal_deriv_integrable (b := b) ha
  have hp := integrableOn_mul_sum_Icc (fun n ↦ ArithmeticFunction.vonMangoldt n) (m := 0) ha.le hi
  have ht := hi.mul_continuousOn continuousOn_id isCompact_Icc
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  refine (hp.sub ht).congr_fun ?_ measurableSet_Icc
  intro t _
  change
    deriv (fun t : ℝ ↦ t⁻¹) t * (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) -
        deriv (fun t : ℝ ↦ t⁻¹) t * t =
      _
  rw [← Chebyshev.psi_eq_sum_Icc, ← mul_sub, mul_comm]

private theorem reciprocal_error_integral_bound (hRH : RiemannHypothesis) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hlog : 23 ≤ Real.log a) :
    |∫ t in a..b, (Chebyshev.psi t - t) * deriv (fun t : ℝ ↦ t⁻¹) t| ≤
      0.00026 * (Real.log b - Real.log a) := by
  have hi := reciprocal_error_integrable ha hab
  have hb := ha.trans_le hab
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_inv₀.mono (fun t ht ↦ Set.mem_compl_singleton_iff.mpr (ha.trans_le ht.1).ne')
  have hj := hcont.intervalIntegrable (μ := MeasureTheory.volume)
  have hmono :=
    intervalIntegral.integral_mono_on hab hi.abs (hj.const_mul 0.00026)
      (fun t ht ↦ by
        have ht₀ := ha.trans_le ht.1
        have hE := reciprocal_psi_error_le hRH ht₀ (hlog.trans (Real.log_le_log ha ht.1))
        rw [(hasDerivAt_inv ht₀.ne').deriv, abs_mul, abs_neg,
          abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t)), ← inv_pow, pow_two, ← mul_assoc]
        exact
          mul_le_mul_of_nonneg_right (by simpa only [div_eq_mul_inv] using hE)
            (inv_nonneg.mpr ht₀.le))
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans (hmono.trans_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb, Real.log_div hb.ne' ha.ne']

/-- On logarithmic intervals `23 ≤ log a ≤ log b ≤ 28.25`, the reciprocal Mangoldt
sum differs from `log b - log a` by less than `0.002` under RH.
The centered Abel identity keeps both endpoint errors and the integrated error. -/
theorem reciprocal_mangoldt_interval_error (hRH : RiemannHypothesis) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hlog : 23 ≤ Real.log a) (hbLog : Real.log b ≤ 28.25) :
    |(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ)) -
          (Real.log b - Real.log a)| <
      0.002 := by
  have hb := ha.trans_le hab
  have hid :=
    mangoldt_centered_abel_interval ha.le hab (f := fun t : ℝ ↦ t⁻¹)
      (fun t ht ↦ (hasDerivAt_inv (ha.trans_le ht.1).ne').differentiableAt)
      (reciprocal_deriv_integrable ha)
  rw [integral_inv_of_pos ha hb, Real.log_div hb.ne' ha.ne'] at hid
  simp only [← div_eq_mul_inv] at hid
  have hψ (t : ℝ) (ht : 0 < t) (hs : 23 ≤ Real.log t) : |(Chebyshev.psi t - t) / t| ≤ 0.00026 := by
    rw [abs_div, abs_of_nonneg ht.le]
    exact reciprocal_psi_error_le hRH ht hs
  have haψ := abs_le.mp (hψ a ha hlog)
  have hbψ := abs_le.mp (hψ b hb (hlog.trans (Real.log_le_log ha hab)))
  have herr := abs_le.mp (reciprocal_error_integral_bound hRH ha hab hlog)
  rw [hid, abs_lt]
  exact
    ⟨by linarith only [haψ.2, hbψ.1, herr.2, hlog, hbLog], by
      linarith only [haψ.1, hbψ.2, herr.1, hlog, hbLog]⟩

/-- The squared logarithm damped by the reciprocal square root. -/
private noncomputable def reciprocalLogDecay (x : ℝ) : ℝ :=
  Real.log x ^ 2 * Real.exp (-Real.log x / 2)

/-- A decreasing antiderivative envelope for the reciprocal logarithmic error. -/
private noncomputable def reciprocalLogTail (x : ℝ) : ℝ :=
  (2 * Real.log x ^ 2 + 8 * Real.log x + 16) * Real.exp (-Real.log x / 2)

private theorem reciprocal_log_tail_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt reciprocalLogTail (-(reciprocalLogDecay x / x)) x := by
  have hl := Real.hasDerivAt_log hx.ne'
  have h₁ := (((hl.pow 2).const_mul 2).add (hl.const_mul 8)).add_const 16
  have h₂ := (hl.neg.div_const 2).exp
  unfold reciprocalLogTail reciprocalLogDecay
  convert h₁.mul h₂ using 1
  norm_num only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply, div_eq_mul_inv, Nat.cast_ofNat]
  ring

private theorem reciprocal_log_decay_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, reciprocalLogDecay t / t) = reciprocalLogTail a - reciprocalLogTail b := by
  have hd :
    ∀ t ∈ Set.Ioo a b, HasDerivAt (fun t ↦ -reciprocalLogTail t) (reciprocalLogDecay t / t) t := by
    intro t ht
    change HasDerivAt (-reciprocalLogTail) (reciprocalLogDecay t / t) t
    simpa only [neg_neg] using (reciprocal_log_tail_deriv (ha.trans ht.1)).neg
  have hl : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono (fun t ht ↦ (ha.trans_le ht.1).ne')
  have he : ContinuousOn (fun t ↦ Real.exp (-Real.log t / 2)) (Set.Icc a b) :=
    Real.continuous_exp.comp_continuousOn (hl.neg.div_const 2)
  have hf : ContinuousOn (fun t ↦ reciprocalLogDecay t / t) (Set.Icc a b) :=
    ((hl.pow 2).mul he).div continuousOn_id (fun t ht ↦ (ha.trans_le ht.1).ne')
  have hI : IntervalIntegrable (fun t ↦ reciprocalLogDecay t / t) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hf
  have hC : ContinuousOn (fun t ↦ -reciprocalLogTail t) (Set.Icc a b) :=
    (((((hl.pow 2).const_mul 2).add (hl.const_mul 8)).add continuousOn_const).mul he).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hC hd hI]
  ring

private theorem reciprocal_log_relative_error (hRH : RiemannHypothesis) {t : ℝ} (ht : 0 < t)
    (hs : 8 ≤ Real.log t) : |Chebyshev.psi t - t| / t ≤ reciprocalLogDecay t / (8 * Real.pi) := by
  have h8 : (101 : ℝ) ≤ Real.exp 8 := by
    calc
      _ ≤ (2.718 : ℝ) ^ 8 := by norm_num only
      _ ≤ Real.exp 1 ^ 8 :=
        pow_le_pow_left₀ (by norm_num only) (by linarith only [Real.exp_one_gt_d9]) _
      _ = _ := by
        rw [← Real.exp_natCast_mul]; norm_num only
  have ht₁ := h8.trans ((Real.exp_le_exp.mpr hs).trans_eq (Real.exp_log ht))
  have hψ := psi_lee_nosal_of_RH hRH ht₁
  have hE : (Real.sqrt t)⁻¹ = Real.exp (-Real.log t / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, ← Real.exp_neg]
    congr 1
    ring
  have hs₀ := (by norm_num only : (0 : ℝ) ≤ 8).trans hs
  have hln := Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 8).trans hs)
  have hsq : Real.log t * (Real.log t - Real.log (Real.log t)) ≤ Real.log t ^ 2 := by
    nlinarith only [mul_nonneg hs₀ hln]
  calc
    _ = (|Chebyshev.psi t - t| / Real.sqrt t) * (Real.sqrt t)⁻¹ := by
      rw [← div_eq_mul_inv, div_div, Real.mul_self_sqrt ht.le]
    _ ≤ (Real.log t ^ 2 / (8 * Real.pi)) * (Real.sqrt t)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (hψ.trans (div_le_div_of_nonneg_right hsq (mul_nonneg (by norm_num only) Real.pi_pos.le)))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = _ := by
      rw [hE]; unfold reciprocalLogDecay; ring

private theorem reciprocal_log_integral_error (hRH : RiemannHypothesis) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hlog : 8 ≤ Real.log a) :
    |∫ t in a..b, (Chebyshev.psi t - t) * deriv (fun t : ℝ ↦ t⁻¹) t| ≤
      (reciprocalLogTail a - reciprocalLogTail b) / (8 * Real.pi) := by
  have hi := reciprocal_error_integrable ha hab
  have hl : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono (fun t ht ↦ (ha.trans_le ht.1).ne')
  have he : ContinuousOn (fun t ↦ Real.exp (-Real.log t / 2)) (Set.Icc a b) :=
    Real.continuous_exp.comp_continuousOn (hl.neg.div_const 2)
  have hf : ContinuousOn (fun t ↦ reciprocalLogDecay t / t) (Set.Icc a b) :=
    ((hl.pow 2).mul he).div continuousOn_id (fun t ht ↦ (ha.trans_le ht.1).ne')
  have hcont : ContinuousOn (fun t ↦ reciprocalLogDecay t / t / (8 * Real.pi)) (Set.uIcc a b) :=
    (Set.uIcc_of_le hab).symm ▸ hf.div_const (8 * Real.pi)
  have hj := hcont.intervalIntegrable (μ := MeasureTheory.volume)
  have hmono :=
    intervalIntegral.integral_mono_on hab hi.abs hj
      (fun t ht ↦ by
        have ht₀ := ha.trans_le ht.1
        have hE := reciprocal_log_relative_error hRH ht₀ (hlog.trans (Real.log_le_log ha ht.1))
        calc
          _ = |Chebyshev.psi t - t| / t / t := by
            rw [(hasDerivAt_inv ht₀.ne').deriv, abs_mul, abs_neg,
              abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t)), ← div_eq_mul_inv, div_div, pow_two]
          _ ≤ (reciprocalLogDecay t / (8 * Real.pi)) / t := div_le_div_of_nonneg_right hE ht₀.le
          _ = _ := by rw [div_div, div_div, mul_comm (8 * Real.pi)])
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans (hmono.trans_eq ?_)
  rw [intervalIntegral.integral_div, reciprocal_log_decay_integral ha hab]

/-- The error of a reciprocal Mangoldt interval, centered at the exact
left Chebyshev boundary term. The right endpoint is retained in the
integrated logarithmic error rather than discarded. -/
public theorem reciprocal_mangoldt_left_centered (hRH : RiemannHypothesis) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hlog : 8 ≤ Real.log a) :
    |(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ)) -
            (Real.log b - Real.log a) +
          (Chebyshev.psi a - a) / a| ≤
      ((2 * Real.log a ^ 2 + 8 * Real.log a + 16) * Real.exp (-Real.log a / 2) -
          (Real.log b ^ 2 + 8 * Real.log b + 16) * Real.exp (-Real.log b / 2)) /
        (8 * Real.pi) := by
  have hb := ha.trans_le hab
  have hid :=
    mangoldt_centered_abel_interval ha.le hab (f := fun t : ℝ ↦ t⁻¹)
      (fun t ht ↦ (hasDerivAt_inv (ha.trans_le ht.1).ne').differentiableAt)
      (reciprocal_deriv_integrable ha)
  rw [integral_inv_of_pos ha hb, Real.log_div hb.ne' ha.ne'] at hid
  simp only [← div_eq_mul_inv] at hid
  have hr : |(Chebyshev.psi b - b) / b| ≤ reciprocalLogDecay b / (8 * Real.pi) := by
    rw [abs_div, abs_of_pos hb]
    exact reciprocal_log_relative_error hRH hb (hlog.trans (Real.log_le_log ha hab))
  have hE := reciprocal_log_integral_error hRH ha hab hlog
  have hsum := abs_le.mp hE
  have hend := abs_le.mp hr
  calc
    _ ≤
        reciprocalLogDecay b / (8 * Real.pi) +
          (reciprocalLogTail a - reciprocalLogTail b) / (8 * Real.pi) :=
      by
      rw [abs_le]
      constructor <;> linarith only [hid, hsum.1, hsum.2, hend.1, hend.2]
    _ = _ := by
      unfold reciprocalLogDecay reciprocalLogTail; ring

/-- Under RH, the reciprocal Mangoldt sum differs from the logarithmic length
by at most the integrated error and both Chebyshev boundary errors. This form
retains their dependence on both endpoints. -/
public theorem reciprocal_mangoldt_interval_sharp (hRH : RiemannHypothesis) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hlog : 8 ≤ Real.log a) :
    |(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ)) -
          (Real.log b - Real.log a)| ≤
      ((3 * Real.log a ^ 2 + 8 * Real.log a + 16) * Real.exp (-Real.log a / 2) -
          (Real.log b ^ 2 + 8 * Real.log b + 16) * Real.exp (-Real.log b / 2)) /
        (8 * Real.pi) := by
  have h := abs_le.mp (reciprocal_mangoldt_left_centered hRH ha hab hlog)
  have hleft : |(Chebyshev.psi a - a) / a| ≤ reciprocalLogDecay a / (8 * Real.pi) := by
    rw [abs_div, abs_of_pos ha]
    exact reciprocal_log_relative_error hRH ha hlog
  have he := abs_le.mp hleft
  have heq :
    ((3 * Real.log a ^ 2 + 8 * Real.log a + 16) * Real.exp (-Real.log a / 2) -
          (Real.log b ^ 2 + 8 * Real.log b + 16) * Real.exp (-Real.log b / 2)) /
        (8 * Real.pi) =
      ((2 * Real.log a ^ 2 + 8 * Real.log a + 16) * Real.exp (-Real.log a / 2) -
            (Real.log b ^ 2 + 8 * Real.log b + 16) * Real.exp (-Real.log b / 2)) /
          (8 * Real.pi) +
        reciprocalLogDecay a / (8 * Real.pi) := by
    unfold reciprocalLogDecay
    ring
  rw [heq, abs_le]
  constructor <;> linarith only [h.1, h.2, he.1, he.2]

/-- Under RH and with log a at least 8, the reciprocal Mangoldt interval
has the stated lower bound relative to its logarithmic length. The
integrated logarithmic error absorbs the upper endpoint error. -/
public theorem reciprocal_mangoldt_interval_lower (hRH : RiemannHypothesis) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hlog : 8 ≤ Real.log a) :
    Real.log b - Real.log a -
        ((3 * Real.log a ^ 2 + 8 * Real.log a + 16) * Real.exp (-Real.log a / 2)) / (8 * Real.pi) ≤
      ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
  have h := (abs_le.mp (reciprocal_mangoldt_interval_sharp hRH ha hab hlog)).1
  have hnonneg :
    0 ≤ (Real.log b ^ 2 + 8 * Real.log b + 16) * Real.exp (-Real.log b / 2) / (8 * Real.pi) := by
    have hb := hlog.trans (Real.log_le_log ha hab)
    exact
      div_nonneg (mul_nonneg (by nlinarith only [hb, sq_nonneg (Real.log b)]) (Real.exp_pos _).le)
        (mul_nonneg (by norm_num only) Real.pi_pos.le)
  rw [sub_div] at h
  linarith only [h, hnonneg]

end PseudoPrime.AnalyticNumberTheory.Arithmetic
