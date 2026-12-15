/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCFourier
public import PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCPrimeSum
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.MellinGammaPair
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplinePairArithmetic
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineMellinLimits
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineMellinLimits
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import PseudoPrime.PrimeTestBounds.MillerRabin.SplineGammaFourier
import PseudoPrime.Analysis.CauchyWeightedIntegrals
import PseudoPrime.AnalyticNumberTheory.Gamma.NumericalDigammaBounds
import PseudoPrime.AnalyticNumberTheory.DirichletL.GammaFactorLogDeriv
import PseudoPrime.Analysis.LogDirichletNumericalBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Appendix C upper-bound correction terms -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private noncomputable def pairGammaWeight (t : ℝ) : ℝ :=
  (logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + Complex.I * t)).re

private theorem pair_digamma_abs_le (t : ℝ) :
    |(Complex.digamma (((1 / 4 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ))).re| ≤
      12 + (1 / 4 + |t| / 2) := by
  let s : ℂ := ((1 / 4 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)
  have hs : s.re = 1 / 4 := by
    simp only [s, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have h :=
    AnalyticNumberTheory.Gamma.norm_digamma_sub_log_shift_le (by norm_num only : (0 : ℝ) < 1 / 4)
      hs.ge
  have he : |(Complex.digamma s).re - Real.log ‖s + 1‖| ≤ 12 := by
    have hreal := (Complex.abs_re_le_norm _).trans h
    rw [Complex.sub_re, Complex.log_re] at hreal
    exact
      hreal.trans
        (by
          have hb := AnalyticNumberTheory.Gamma.digammaLogErrorBound_le_eight
          norm_num only [inv_div, inv_one, div_one] at *
          linarith only [hb])
  have hnorm : (5 / 4 : ℝ) ≤ ‖s + 1‖ := by
    have hreal : (s + 1).re = 5 / 4 := by
      rw [Complex.add_re, hs, Complex.one_re]
      norm_num only
    rw [← hreal]
    exact Complex.re_le_norm _
  have hlog0 : 0 ≤ Real.log ‖s + 1‖ :=
    Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 5 / 4).trans hnorm)
  have hlog : Real.log ‖s + 1‖ ≤ 1 / 4 + |t| / 2 := by
    have hst : ‖s‖ ≤ 1 / 4 + |t| / 2 := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_div t 2, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 1 / 4),
        abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 2)]
    have hst' := (norm_add_le s (1 : ℂ)).trans (add_le_add hst (le_of_eq (norm_one (α := ℂ))))
    have hp : 0 < ‖s + 1‖ := (by norm_num only : (0 : ℝ) < 5 / 4).trans_le hnorm
    linarith only [Real.log_le_sub_one_of_pos hp, hst']
  change |(Complex.digamma s).re| ≤ _
  calc
    _ ≤ |(Complex.digamma s).re - Real.log ‖s + 1‖| + Real.log ‖s + 1‖ := by
      simpa only [sub_zero, abs_of_nonneg hlog0] using
        abs_sub_le (Complex.digamma s).re (Real.log ‖s + 1‖) 0
    _ ≤ _ := add_le_add he hlog

private theorem pair_gamma_weight_le (t : ℝ) : |pairGammaWeight t| ≤ 8 + |t| := by
  let s : ℂ := ((1 / 2 : ℝ) : ℂ) + Complex.I * t
  let u : ℂ := ((1 / 4 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)
  have hu : s / 2 = u := by
    simp only [s, u, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hure : u.re = 1 / 4 := by
    simp only [u, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hpos : 0 < (s / 2).re := by
    rw [hu, hure]; norm_num only
  have hpi : 1 ≤ Real.pi := (by norm_num only : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le
  have hlog0 : 0 ≤ Real.log Real.pi := Real.log_nonneg hpi
  have hlog : Real.log Real.pi ≤ 3 := by
    linarith only [Real.log_le_sub_one_of_pos Real.pi_pos, Real.pi_lt_four]
  have h : (logDeriv Complex.Gammaℝ s).re = ((Complex.digamma u).re - Real.log Real.pi) / 2 := by
    rw [AnalyticNumberTheory.DirichletL.logDeriv_Gammaℝ_of_half_ne_neg_nat
        (AnalyticNumberTheory.Gamma.not_neg_nat_of_re_pos hpos),
      hu]
    simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.log_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring
  change |(logDeriv Complex.Gammaℝ s).re| ≤ _
  rw [h, abs_div, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 2)]
  have ha :
    |(Complex.digamma u).re - Real.log Real.pi| ≤ |(Complex.digamma u).re| + Real.log Real.pi := by
    simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hlog0] using
      abs_sub_le (Complex.digamma u).re 0 (Real.log Real.pi)
  linarith only [ha, pair_digamma_abs_le t, hlog, abs_nonneg t]

/-- Weaken quartic Fourier decay to the quadratic denominator used for the
Gamma integral, the zero sum and the compact approximation. The comparison
of denominators holds for all real frequencies, including zero. -/
private theorem pair_formula_weak_decay {c t : ℝ} (hc : 0 ≤ c) :
    c / (1 + t ^ 2) ^ 2 ≤ c / (1 / 4 + t ^ 2) := by
  exact
    div_le_div_of_nonneg_left hc (add_pos_of_pos_of_nonneg (by norm_num only) (sq_nonneg _))
      (by nlinarith only [sq_nonneg t, sq_nonneg (t ^ 2)])

/-- An even real test with quartic spectral decay has normalized Gamma
correction at most five times its spectral coefficient. The bound
integrates the affine majorant using the two Cauchy moments. -/
theorem pair_gamma_bound {f : ℝ → ℝ} (he : Function.Even f) (hi : MeasureTheory.Integrable f)
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ t, ‖splineAngularFourier f t‖ ≤ B / (1 + t ^ 2) ^ 2) :
    |((1 / (2 * Real.pi) : ℝ) •
            AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re| ≤
      5 * B := by
  let F (t : ℝ) := (splineAngularFourier f t).re
  have hci : MeasureTheory.Integrable (fun x ↦ (f x : ℂ)) := Complex.ofRealCLM.integrable_comp hi
  have hweak (t : ℝ) : ‖splineAngularFourier f t‖ ≤ B / (1 / 4 + t ^ 2) :=
    (hF t).trans (pair_formula_weak_decay hB)
  rw [spline_gamma_pair_re he hci hB hweak]
  let g (t : ℝ) := 8 * (1 / (1 + t ^ 2) ^ 2) + |t| / (1 + t ^ 2) ^ 2
  have hgi : MeasureTheory.Integrable g :=
    ((Analysis.integrable_cauchy_power (n := 2) (by decide)).const_mul _).add
      Analysis.integrable_cauchy_abs
  have hge : (∫ t : ℝ, g t) = 4 * Real.pi + 1 := by
    unfold g
    rw [MeasureTheory.integral_add
        ((Analysis.integrable_cauchy_power (n := 2) (by decide)).const_mul _)
        Analysis.integrable_cauchy_abs,
      MeasureTheory.integral_const_mul, Analysis.integral_cauchy_power_two,
      Analysis.integral_cauchy_abs]
    ring
  have hpoint (t : ℝ) : |pairGammaWeight t * F t| ≤ B * g t := by
    rw [abs_mul]
    have h :=
      mul_le_mul (pair_gamma_weight_le t) ((Complex.abs_re_le_norm _).trans (hF t)) (abs_nonneg _)
        (add_nonneg (by norm_num only) (abs_nonneg _) : (0 : ℝ) ≤ 8 + |t|)
    refine h.trans_eq ?_
    unfold g
    ring
  have habs : |∫ t : ℝ, pairGammaWeight t * F t| ≤ B * (4 * Real.pi + 1) := by
    have h :=
      MeasureTheory.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
        (fun t ↦ pairGammaWeight t * F t)
    simp only [Real.norm_eq_abs] at h
    refine h.trans ?_
    have hm :=
      MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hgi.const_mul B) (Filter.Eventually.of_forall hpoint)
    rwa [MeasureTheory.integral_const_mul, hge] at hm
  change |(1 / Real.pi) * ∫ t : ℝ, pairGammaWeight t * F t| ≤ _
  rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one Real.pi_pos.le)]
  refine (mul_le_mul_of_nonneg_left habs (one_div_nonneg.mpr Real.pi_pos.le)).trans ?_
  rw [one_div_mul_eq_div, div_le_iff₀ Real.pi_pos]
  calc
    _ ≤ B * (5 * Real.pi) := mul_le_mul_of_nonneg_left (by linarith only [Real.pi_gt_three]) hB
    _ = _ := by ring

/-- Each of the two tests used in Appendix C satisfies the same numerical
bound for the normalized Gamma correction. -/
theorem pair_gamma_corrections (S : ℝ) :
    ∀ f ∈ ({pairSignedTest S, pairKernelCorrelation} : Set (ℝ → ℝ)),
      |((1 / (2 * Real.pi) : ℝ) •
              AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re| ≤
        5 * (25000 : ℝ) ^ 2 := by
  intro f hf
  rcases (Set.mem_insert_iff.mp hf) with h | h
  · subst f
    have ⟨_, he, hi⟩ := pair_signed_test_regular S
    apply pair_gamma_bound he hi (sq_nonneg (25000 : ℝ))
    intro t
    simpa only [div_pow] using (pair_test_fourier_decay S t).1
  · have h' := Set.mem_singleton_iff.mp h
    subst f
    have ⟨_, he, hi⟩ := pair_correlation_regular
    apply pair_gamma_bound he hi (sq_nonneg (25000 : ℝ))
    intro t
    simpa only [div_pow] using (pair_test_fourier_decay S t).2

private noncomputable def logTailTerm (r : ℝ) (m : ℕ) : ℝ :=
  Real.log m * (m : ℝ) ^ (-r - 1)

private theorem log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) : Real.log x ≤ x ^ δ / δ := by
  rw [le_div_iff₀ hδ, Real.rpow_def_of_pos hx]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

private theorem log_tail_summable {r : ℝ} (hr : 0 < r) : Summable (logTailTerm r) := by
  have hp : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-(r / 2) - 1)) :=
    Analysis.summable_neg_rpow (half_pos hr)
  apply (hp.div_const (r / 2)).of_nonneg_of_le
  · intro m
    exact mul_nonneg (Real.log_natCast_nonneg m) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · intro m
    by_cases hm : m = 0
    · simp only [hm, logTailTerm, Nat.cast_zero, Real.log_zero, zero_mul]
      exact div_nonneg (Real.rpow_nonneg (le_refl (0 : ℝ)) _) (half_pos hr).le
    · have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      unfold logTailTerm
      refine
        (mul_le_mul_of_nonneg_right (log_le_rpow_div hm0 (half_pos hr))
              (Real.rpow_nonneg hm0.le _)).trans_eq
          ?_
      rw [div_mul_eq_mul_div, ← Real.rpow_add hm0, show r / 2 + (-r - 1) = -(r / 2) - 1 by ring]

private theorem log_tail_at_quarter : (∑' m : ℕ, logTailTerm (1 / 4) m) ≤ 17 := by
  exact (Analysis.tsum_logPower_le (by norm_num only : (0 : ℝ) < 1 / 4)).trans (by norm_num only)

private theorem log_tail_at_eighth : (∑' m : ℕ, logTailTerm (1 / 8) m) ≤ 65 := by
  exact (Analysis.tsum_logPower_le (by norm_num only : (0 : ℝ) < 1 / 8)).trans (by norm_num only)

private theorem pair_prime_exp_factor {m : ℕ} (hm : 0 < m) :
    Real.exp (-(3 / 4 : ℝ) * Real.log m) / √(m : ℝ) = (m : ℝ) ^ (-5 / 4 : ℝ) := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [show -(3 / 4 : ℝ) * Real.log m = Real.log m * -(3 / 4) by ring, ← Real.rpow_def_of_pos hp,
    Real.sqrt_eq_rpow, ← Real.rpow_sub hp, show -(3 / 4 : ℝ) - 1 / 2 = -5 / 4 by norm_num only]

/-- Absolute prime-power weight of a test at a logarithmic argument.
The sum of these weights controls any real twist of magnitude at most one. -/
noncomputable def pairPrimeAbs (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt m * |f (Real.log m)| / √(m : ℝ)

private theorem pair_prime_abs_nonneg (f : ℝ → ℝ) (m : ℕ) : 0 ≤ pairPrimeAbs f m :=
  div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _)) (Real.sqrt_nonneg _)

/-- The absolute prime-power sum of the autocorrelation converges and
is below eight billion, before the paired explicit-formula factor two. -/
theorem pair_correlation_prime_bound :
    Summable (pairPrimeAbs pairKernelCorrelation) ∧
      (∑' m : ℕ, pairPrimeAbs pairKernelCorrelation m) ≤ 8000000000 := by
  let C : ℝ := (25000 : ℝ) ^ 2 / (3 / 2)
  have hC : 0 ≤ C := by norm_num only [C]
  have hpoint (m : ℕ) : pairPrimeAbs pairKernelCorrelation m ≤ C * logTailTerm (1 / 4) m := by
    by_cases hm : m = 0
    · simp only [hm, pairPrimeAbs, logTailTerm, ArithmeticFunction.map_zero, Nat.cast_zero,
        Real.log_zero, zero_mul, mul_zero, zero_div, le_refl]
    · have hp := Nat.pos_of_ne_zero hm
      have hlog : 0 ≤ Real.log m := Real.log_natCast_nonneg _
      have h := pair_kernel_correlation_decay (Real.log m)
      rw [abs_of_nonneg hlog, mul_div_right_comm] at h
      refine
        (div_le_div_of_nonneg_right
              (mul_le_mul ArithmeticFunction.vonMangoldt_le_log h (abs_nonneg _) hlog)
              (Real.sqrt_nonneg _)).trans_eq
          ?_
      change Real.log m * (C * Real.exp (-(3 / 4 : ℝ) * Real.log m)) / √(m : ℝ) = _
      rw [← mul_assoc, mul_div_assoc, pair_prime_exp_factor hp]
      unfold logTailTerm
      rw [show -(1 / 4 : ℝ) - 1 = -5 / 4 by norm_num only]
      ring
  have hs := (log_tail_summable (by norm_num only : (0 : ℝ) < 1 / 4)).mul_left C
  have hf := hs.of_nonneg_of_le (pair_prime_abs_nonneg pairKernelCorrelation) hpoint
  refine ⟨hf, (hf.tsum_le_tsum hpoint hs).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left log_tail_at_quarter hC).trans (by norm_num only [C])

/-- The squared coefficient times the exponential is nonnegative at every
shift. This permits multiplication in the pointwise and summed mirror bounds. -/
private theorem mirror_coeff_nonneg (S : ℝ) :
    0 ≤ (25000 : ℝ) ^ 2 * Real.exp (-(3 / 4 : ℝ) * S) := by
  exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

private theorem pair_mirror_prime_term {S : ℝ} (hS : 0 ≤ S) (m : ℕ) :
    pairPrimeAbs (fun v ↦ pairKernelDensity (S + v)) m ≤
      ((25000 : ℝ) ^ 2 * Real.exp (-(3 / 4 : ℝ) * S)) *
        (S * logTailTerm (1 / 4) m + 8 * logTailTerm (1 / 8) m) := by
  let C : ℝ := (25000 : ℝ) ^ 2 * Real.exp (-(3 / 4 : ℝ) * S)
  by_cases hm : m = 0
  · simp only [hm, pairPrimeAbs, logTailTerm, ArithmeticFunction.map_zero, Nat.cast_zero,
      Real.log_zero, zero_mul, mul_zero, zero_div, add_zero, le_refl]
  have hp := Nat.pos_of_ne_zero hm
  have hpr : 0 < (m : ℝ) := Nat.cast_pos.mpr hp
  have hlog : 0 ≤ Real.log m := Real.log_natCast_nonneg _
  have h := pair_kernel_density_decay (add_nonneg hS hlog)
  rw [mul_add (-(3 / 4 : ℝ)), Real.exp_add] at h
  refine
    (div_le_div_of_nonneg_right
          (mul_le_mul ArithmeticFunction.vonMangoldt_le_log h (abs_nonneg _) hlog)
          (Real.sqrt_nonneg _)).trans
      ?_
  have he :
    Real.log m *
          ((25000 : ℝ) ^ 2 * (S + Real.log m) *
            (Real.exp (-(3 / 4 : ℝ) * S) * Real.exp (-(3 / 4 : ℝ) * Real.log m))) /
        √(m : ℝ) =
      C * (S + Real.log m) * (Real.log m * (m : ℝ) ^ (-5 / 4 : ℝ)) := by
    rw [show
        Real.log m *
            ((25000 : ℝ) ^ 2 * (S + Real.log m) *
              (Real.exp (-(3 / 4 : ℝ) * S) * Real.exp (-(3 / 4 : ℝ) * Real.log m))) =
          (C * (S + Real.log m) * Real.log m) * Real.exp (-(3 / 4 : ℝ) * Real.log m)
        by
        unfold C; ring,
      mul_div_assoc, pair_prime_exp_factor hp]
    ring
  rw [he, mul_assoc, add_mul]
  apply mul_le_mul_of_nonneg_left _ (mirror_coeff_nonneg S : 0 ≤ C)
  apply add_le_add
  · unfold logTailTerm
    rw [show -(1 / 4 : ℝ) - 1 = -5 / 4 by norm_num only]
  · have hlogb :=
      mul_le_mul_of_nonneg_right (log_le_rpow_div hpr (by norm_num only : (0 : ℝ) < 1 / 8))
        (mul_nonneg hlog (Real.rpow_nonneg hpr.le (-5 / 4 : ℝ)))
    refine hlogb.trans_eq ?_
    calc
      _ = 8 * (Real.log m * ((m : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ) ^ (-5 / 4 : ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hpr, show (1 / 8 : ℝ) + -5 / 4 = -(1 / 8) - 1 by norm_num only]
        rfl

private theorem pair_mirror_scale {S : ℝ} (hS : 82 ≤ S) :
    ((25000 : ℝ) ^ 2 * Real.exp (-(3 / 4 : ℝ) * S)) * (17 * S + 520) ≤ 1 := by
  have hmono : (S + 31) / Real.exp (3 / 4 * S) ≤ 113 / Real.exp (123 / 2) := by
    apply (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).mpr
    have h : S + 31 ≤ 113 * Real.exp ((3 / 4 : ℝ) * (S - 82)) := by
      linarith only [hS, Real.add_one_le_exp ((3 / 4 : ℝ) * (S - 82))]
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (123 / 2)).le
    rwa [mul_assoc, ← Real.exp_add, show (3 / 4 : ℝ) * (S - 82) + 123 / 2 = 3 / 4 * S by ring] at h'
  have he : (10 : ℝ) ^ 15 ≤ Real.exp (123 / 2) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hp := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2) h2 60
    have he60 : Real.exp 1 ^ 60 = Real.exp 60 := by
      rw [show (60 : ℝ) = 1 * (((60 : ℕ) : ℝ)) by norm_num only, Real.exp_mul, Real.rpow_natCast]
    exact
      (by norm_num only : (10 : ℝ) ^ 15 ≤ 2 ^ 60).trans
        ((hp.trans_eq he60).trans (Real.exp_le_exp.mpr (by norm_num only)))
  calc
    _ ≤ (25000 : ℝ) ^ 2 * Real.exp (-(3 / 4 : ℝ) * S) * (17 * (S + 31)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hS]) (mirror_coeff_nonneg S)
    _ = ((25000 : ℝ) ^ 2 * 17) * ((S + 31) / Real.exp (3 / 4 * S)) := by
      rw [neg_mul, Real.exp_neg]
      ring
    _ ≤ ((25000 : ℝ) ^ 2 * 17) * (113 / (10 : ℝ) ^ 15) :=
      mul_le_mul_of_nonneg_left
        (hmono.trans (div_le_div_of_nonneg_left (by norm_num only) (by norm_num only) he))
        (by norm_num only)
    _ ≤ _ := by norm_num only

/-- The reflected prime-power sum converges absolutely and is bounded
by one throughout the Appendix C range. -/
theorem pair_mirror_prime_bound {S : ℝ} (hS : 82 ≤ S) :
    Summable (pairPrimeAbs (fun v ↦ pairKernelDensity (S + v))) ∧
      (∑' m : ℕ, pairPrimeAbs (fun v ↦ pairKernelDensity (S + v)) m) ≤ 1 := by
  let C : ℝ := (25000 : ℝ) ^ 2 * Real.exp (-(3 / 4 : ℝ) * S)
  have hS0 : 0 ≤ S := (by norm_num only : (0 : ℝ) ≤ 82).trans hS
  have hC : 0 ≤ C := mirror_coeff_nonneg S
  have h1 := (log_tail_summable (by norm_num only : (0 : ℝ) < 1 / 4)).mul_left S
  have h2 := (log_tail_summable (by norm_num only : (0 : ℝ) < 1 / 8)).mul_left (8 : ℝ)
  have hs := (h1.add h2).mul_left C
  have hpoint := pair_mirror_prime_term hS0
  have hf := hs.of_nonneg_of_le (pair_prime_abs_nonneg _) hpoint
  refine ⟨hf, (hf.tsum_le_tsum hpoint hs).trans ?_⟩
  rw [tsum_mul_left, h1.tsum_add h2, tsum_mul_left, tsum_mul_left]
  have hb :=
    add_le_add (mul_le_mul_of_nonneg_left log_tail_at_quarter hS0)
      (mul_le_mul_of_nonneg_left log_tail_at_eighth (by norm_num only : (0 : ℝ) ≤ 8))
  norm_num only at hb
  rw [mul_comm S 17] at hb
  exact (mul_le_mul_of_nonneg_left hb hC).trans (pair_mirror_scale hS)

/-- The normalized real Gamma correction for an even real test in the
primitive even character explicit formula. -/
@[expose]
noncomputable def pairGammaCorrection (f : ℝ → ℝ) : ℝ :=
  ((1 / (2 * Real.pi) : ℝ) •
      AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re

/-- The real twisted prime-power sum of an untruncated correction test,
with the same inverse square-root weight as the direct prime sum. -/
@[expose]
noncomputable def pairPrimeCorrection (χ : ℕ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑' m : ℕ, ArithmeticFunction.vonMangoldt m * χ m * f (Real.log m) / √(m : ℝ)

private theorem pair_twist_term_le {χ : ℕ → ℝ} (hχ : ∀ m, |χ m| ≤ 1) (f : ℝ → ℝ) (m : ℕ) :
    |ArithmeticFunction.vonMangoldt m * χ m * f (Real.log m) / √(m : ℝ)| ≤ pairPrimeAbs f m := by
  simp only [pairPrimeAbs, abs_div, abs_mul,
    abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := m)),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hχ m))
      (abs_nonneg _)

private theorem pair_twisted_correction_le {χ : ℕ → ℝ} (hχ : ∀ m, |χ m| ≤ 1) {f : ℝ → ℝ}
    (hf : Summable (pairPrimeAbs f)) : |pairPrimeCorrection χ f| ≤ ∑' m : ℕ, pairPrimeAbs f m := by
  let g (m : ℕ) := ArithmeticFunction.vonMangoldt m * χ m * f (Real.log m) / √(m : ℝ)
  have hpoint : ∀ m, |g m| ≤ pairPrimeAbs f m := pair_twist_term_le hχ f
  have ha := hf.of_nonneg_of_le (fun m ↦ abs_nonneg (g m)) hpoint
  have hn : Summable (fun m ↦ ‖g m‖) := by simpa only [Real.norm_eq_abs] using ha
  have h := norm_tsum_le_tsum_norm hn
  simp only [Real.norm_eq_abs] at h
  exact h.trans (ha.tsum_le_tsum hpoint hf)

private theorem pair_dirichlet_twist_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :
    |(χ m).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)

private theorem pair_dirichlet_correction_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {f : ℝ → ℝ}
    (hf : Summable (pairPrimeAbs f)) :
    Summable
      (fun m : ℕ ↦ ArithmeticFunction.vonMangoldt m * (χ m).re * f (Real.log m) / √(m : ℝ)) := by
  apply Summable.of_norm
  simp only [Real.norm_eq_abs]
  exact
    hf.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (pair_twist_term_le (pair_dirichlet_twist_bound χ) f)

/-- In the autocorrelation identity the normalized real paired
arithmetic term is twice the unshifted real prime-power sum. -/
theorem pair_correlation_arithmetic {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ))
          pairKernelCorrelation).re =
      2 * pairPrimeCorrection (fun m ↦ (χ m).re) pairKernelCorrelation := by
  have hf := pair_dirichlet_correction_summable χ pair_correlation_prime_bound.1
  have he (m : ℕ) :
    (ArithmeticFunction.vonMangoldt m / √(m : ℝ)) *
        ((χ m).re * pairKernelCorrelation (Real.log m)) =
      ArithmeticFunction.vonMangoldt m * (χ m).re * pairKernelCorrelation (Real.log m) /
        √(m : ℝ) := by
    ring
  rw [spline_dirichlet_arithmetic_re_summable χ (by simpa only [he] using hf), pairPrimeCorrection]
  simp only [he]

/-- In the modulated identity the paired arithmetic term splits into
the finite direct prime sum and the absolutely summable reflected term. -/
theorem pair_signed_arithmetic {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℝ}
    (hS : 82 ≤ Real.log X + 219 / 200) :
    let S := Real.log X + 219 / 200
    (splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ))
          (pairSignedTest S)).re =
      pairPrimeSum X (fun m ↦ (χ m).re) +
        pairPrimeCorrection (fun m ↦ (χ m).re) (fun v ↦ pairKernelDensity (S + v)) := by
  let S := Real.log X + 219 / 200
  let s : Finset ℕ := Finset.Ioc 1 ⌊Real.exp S⌋₊
  let d (m : ℕ) :=
    ArithmeticFunction.vonMangoldt m * (χ m).re * pairSupportedDensity (S - Real.log m) / √(m : ℝ)
  let r (m : ℕ) :=
    ArithmeticFunction.vonMangoldt m * (χ m).re * pairKernelDensity (S + Real.log m) / √(m : ℝ)
  have hzero (m : ℕ) (hm : m ∉ s) : d m = 0 := by
    by_cases hsmall : m ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsmall with h | h
      · simp only [d, h, ArithmeticFunction.map_zero, zero_mul, zero_div]
      · simp only [d, h, ArithmeticFunction.vonMangoldt_apply_one, zero_mul, zero_div]
    · have hmB : ¬(m : ℝ) ≤ Real.exp S := fun h ↦
        hm (Finset.mem_Ioc.mpr ⟨lt_of_not_ge hsmall, (Nat.le_floor_iff (Real.exp_pos S).le).mpr h⟩)
      have hlog := Real.log_lt_log (Real.exp_pos S) (lt_of_not_ge hmB)
      rw [Real.log_exp] at hlog
      simp only [d, pairSupportedDensity, ite_eq_right (not_le_of_gt (sub_neg.mpr hlog)), mul_zero,
        zero_div]
  have hd : Summable d := summable_of_ne_finset_zero hzero
  have hr : Summable r := pair_dirichlet_correction_summable χ (pair_mirror_prime_bound hS).1
  have hc (m : ℕ) :
    (ArithmeticFunction.vonMangoldt m / √(m : ℝ)) * ((χ m).re * pairSignedTest S (Real.log m)) =
      (d m + r m) / 2 := by
    have hlog : 0 ≤ S + Real.log m :=
      add_nonneg ((by norm_num only : (0 : ℝ) ≤ 82).trans hS) (Real.log_natCast_nonneg _)
    simp only [pairSignedTest, pairSupportedDensity, ite_eq_left hlog, d, r]
    ring
  have ht : (∑' m : ℕ, d m) = pairPrimeSum X (fun m ↦ (χ m).re) := by
    rw [tsum_eq_sum hzero, pairPrimeSum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (Finset.mem_Ioc.mp hm).1)
    have hle : (m : ℝ) ≤ Real.exp S :=
      (Nat.le_floor_iff (Real.exp_pos S).le).mp (Finset.mem_Ioc.mp hm).2
    have hlog := Real.log_le_log hm0 hle
    rw [Real.log_exp] at hlog
    simp only [d, pairSupportedDensity, ite_eq_left (sub_nonneg.mpr hlog), pairPrimeWeight,
      Real.sqrt_eq_rpow, Real.rpow_neg hm0.le]
    ring
  change (splinePairedArithmetic _ (pairSignedTest S)).re = _
  rw [spline_dirichlet_arithmetic_re_summable χ
      (by simpa only [hc] using (hd.add hr).div_const (2 : ℝ))]
  rw [tsum_congr hc, tsum_div_const, hd.tsum_add hr, ht, pairPrimeCorrection]
  ring

/-- The two Dirichlet explicit-formula identities and the zero-sum comparison
imply the numerical single-pair prime upper bound. The Gamma integrals,
the absolute prime-power tails and the direct conductor correction are
all bounded here. -/
theorem pair_prime_upper_of_explicit {q : ℕ} (χ : DirichletCharacter ℂ q) {X d : ℝ} {Z₀ Z₁ : ℂ}
    (hd : 0 ≤ d) (hS : 82 ≤ Real.log X + 219 / 200) (hdX : d ≤ 2 * Real.exp (Real.log X / 2))
    (hzero : -Z₁.re ≤ Z₀.re)
    (h₀ :
      Z₀ +
          splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ))
            pairKernelCorrelation =
        (d : ℂ) * (pairKernelCorrelation 0 : ℂ) +
          (1 / (2 * Real.pi) : ℝ) •
            AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (pairKernelCorrelation x : ℂ))
              (1 / 2))
    (h₁ :
      let S := Real.log X + 219 / 200
      Z₁ +
          splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ))
            (pairSignedTest S) =
        (d : ℂ) * (pairSignedTest S 0 : ℂ) +
          (1 / (2 * Real.pi) : ℝ) •
            AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (pairSignedTest S x : ℂ))
              (1 / 2)) :
    pairPrimeSum X (fun m ↦ (χ m).re) ≤ (pairKernelMass : ℝ) * d + 50000000000 := by
  let S := Real.log X + 219 / 200
  let a (m : ℕ) := (χ m).re
  have hχ : ∀ m, |a m| ≤ 1 := pair_dirichlet_twist_bound χ
  have hdir := pair_conductor_correction hS (by simpa only [S, add_sub_cancel_right] using hdX)
  have hdir' := (mul_le_mul_of_nonneg_left (le_abs_self (pairKernelDensity S)) hd).trans hdir.le
  have hG₀ : pairGammaCorrection pairKernelCorrelation ≤ 5 * (25000 : ℝ) ^ 2 :=
    (le_abs_self _).trans
      (pair_gamma_corrections S _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hG₁ : pairGammaCorrection (pairSignedTest S) ≤ 5 * (25000 : ℝ) ^ 2 :=
    (le_abs_self _).trans (pair_gamma_corrections S _ (Set.mem_insert _ _))
  have hP₀ :=
    (pair_twisted_correction_le hχ pair_correlation_prime_bound.1).trans
      pair_correlation_prime_bound.2
  have hP₁ :=
    (pair_twisted_correction_le hχ (pair_mirror_prime_bound hS).1).trans
      (pair_mirror_prime_bound hS).2
  change |pairPrimeCorrection a (fun v ↦ pairKernelDensity (S + v))| ≤ 1 at hP₁
  have hS' : 0 ≤ S := (by norm_num only : (0 : ℝ) ≤ 82).trans hS
  have hz : pairSignedTest S 0 = pairKernelDensity S := by
    simp only [pairSignedTest, add_zero, sub_zero, pairSupportedDensity, ite_eq_left hS']
    ring
  have e₀ := congrArg Complex.re h₀
  have e₁ := congrArg Complex.re h₁
  have hz' :
    pairSignedTest (Real.log X + 219 / 200) 0 = pairKernelDensity (Real.log X + 219 / 200) := hz
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, pair_kernel_correlation_zero, pair_correlation_arithmetic,
    pair_signed_arithmetic χ hS, hz'] at e₀ e₁
  change
    _ + 2 * pairPrimeCorrection a pairKernelCorrelation =
      d * (pairKernelMass : ℝ) + pairGammaCorrection pairKernelCorrelation at e₀
  change
    _ + (pairPrimeSum X a + pairPrimeCorrection a (fun v ↦ pairKernelDensity (S + v))) =
      d * pairKernelDensity S + pairGammaCorrection (pairSignedTest S) at e₁
  change pairPrimeSum X a ≤ _
  linarith only [hzero, e₀, e₁, hdir', hG₀, hG₁, (abs_le.mp hP₀).1, (abs_le.mp hP₁).1]

/-- Under individual RH, completed zeros have real ordinates in the
angular transform, and their multiplicity-weighted inverse-square mass
is summable. This supplies the zero comparison in the upper bound. -/
theorem pair_dirichlet_zero_compare {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    (S : ℝ) :
    -(splineDirichletMellinZeros χ (pairSignedTest S)).re ≤
      (splineDirichletMellinZeros χ pairKernelCorrelation).re := by
  let Z := AnalyticNumberTheory.DirichletL.CompletedZero χ
  let γ (ρ : Z) := (ρ : ℂ).im
  let w (ρ : Z) : ℝ := analyticOrderNatAt χ.completedLFunction (ρ : ℂ)
  have hw (ρ : Z) : 0 ≤ w ρ := Nat.cast_nonneg _
  have hinv := inv_ne_one.mpr hne
  have hr (ρ : Z) : (ρ : ℂ).re = 1 / 2 :=
    AnalyticNumberTheory.DirichletL.completed_zero_re_eq_half_of_RH hRH hp hinv ρ.property
  have hs : Summable (fun ρ : Z ↦ w ρ / (1 / 4 + (γ ρ) ^ 2)) := by
    refine
      (AnalyticNumberTheory.DirichletL.summable_zero_invSquare_RH hq hRH hp hne hinv
            (show (1 : ℝ) ≤ 1 from le_rfl)).congr
        ?_
    intro ρ
    have hn : ‖(ρ : ℂ) - ((1 : ℝ) : ℂ)‖ ^ 2 = 1 / 4 + (γ ρ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hr]
      simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero, γ]
      ring
    rw [hn]
  let B : ℝ := (25000 : ℝ) ^ 2
  have hweak {f : ℝ → ℝ} (hf : ∀ t, ‖splineAngularFourier f t‖ ≤ B / (1 + t ^ 2) ^ 2) :
    ∀ t, ‖splineAngularFourier f t‖ ≤ B / (1 / 4 + t ^ 2) := fun t ↦
    (hf t).trans (pair_formula_weak_decay (sq_nonneg _))
  have hb₀ :=
    hweak (f := pairKernelCorrelation)
      (fun t ↦ by simpa only [B, div_pow] using (pair_test_fourier_decay S t).2)
  have hb₁ :=
    hweak (f := pairSignedTest S)
      (fun t ↦ by simpa only [B, div_pow] using (pair_test_fourier_decay S t).1)
  have hbound {f : ℝ → ℝ} (hf : ∀ t, ‖splineAngularFourier f t‖ ≤ B / (1 / 4 + t ^ 2)) :
    Summable (fun ρ : Z ↦ w ρ * ‖splineAngularFourier f (γ ρ)‖) := by
    apply (hs.mul_left B).of_nonneg_of_le (fun ρ ↦ mul_nonneg (hw ρ) (norm_nonneg _))
    intro ρ
    exact (mul_le_mul_of_nonneg_left (hf (γ ρ)) (hw ρ)).trans_eq (by ring)
  have heq {f : ℝ → ℝ} (he : Function.Even f)
    (hb : ∀ t, ‖splineAngularFourier f t‖ ≤ B / (1 / 4 + t ^ 2)) :
    (splineDirichletMellinZeros χ f).re = ∑' ρ : Z, w ρ * (splineAngularFourier f (γ ρ)).re := by
    have hm (ρ : Z) :
      mellin (AnalyticNumberTheory.General.logarithmicTestWeight (fun x ↦ (f x : ℂ))) (ρ : ℂ) =
        splineAngularFourier f (γ ρ) := by
      have hcoord : (((1 / 2 : ℝ) : ℂ) + Complex.I * γ ρ) = (ρ : ℂ) := by
        apply Complex.ext
        · simp only [hr, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
        · simp only [γ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re]
      rw [← hcoord]
      exact
        AnalyticNumberTheory.General.mellin_logarithmicTestWeight_criticalLine (fun x ↦ (f x : ℂ))
          (fun x ↦ congrArg Complex.ofReal (he x)) _
    have hi : Summable (fun ρ : Z ↦ (w ρ : ℂ) * splineAngularFourier f (γ ρ)) := by
      apply Summable.of_norm
      simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw _)] using hbound hb
    simp only [splineDirichletMellinZeros, hm]
    change Complex.reCLM (∑' ρ : Z, (w ρ : ℂ) * splineAngularFourier f (γ ρ)) = _
    rw [Complex.reCLM.map_tsum hi]
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  have hmass := hbound hb₀
  simp only [pair_correlation_fourier, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at hmass
  rw [heq (pair_signed_test_regular S).2.1 hb₁, heq pair_correlation_regular.2.1 hb₀]
  exact pair_weighted_zero_sum_le γ w hw S hmass

/-- At a primitive nonprincipal character satisfying individual RH,
the explicit formula for the two Appendix C tests suffices for the
paper's upper bound. All spectral and arithmetic corrections are internal. -/
theorem pair_dirichlet_prime_upper {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {X : ℝ} (hS : 82 ≤ Real.log X + 219 / 200) (hdX : Real.log q ≤ 2 * Real.exp (Real.log X / 2))
    (hFormula :
      ∀ f ∈ ({pairSignedTest (Real.log X + 219 / 200), pairKernelCorrelation} : Set (ℝ → ℝ)),
        splineDirichletMellinZeros χ f +
            splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) f =
          ((Real.log q : ℝ) : ℂ) * (f 0 : ℂ) +
            (1 / (2 * Real.pi) : ℝ) •
              AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)) :
    pairPrimeSum X (fun m ↦ (χ m).re) ≤ (pairKernelMass : ℝ) * Real.log q + 50000000000 := by
  have hq' : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr ((by decide : (1 : ℕ) ≤ 2).trans hq)
  exact
    pair_prime_upper_of_explicit χ (Real.log_nonneg hq') hS hdX
      (pair_dirichlet_zero_compare hq hRH hp hne _)
      (hFormula _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) (hFormula _ (Set.mem_insert _ _))

end PseudoPrime.PrimeTestBounds.MillerRabin
