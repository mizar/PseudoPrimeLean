/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevSpectrum
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiInitial
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiLeeNosal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An explicit bound on the damped integral norm -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Under RH at every x from 101 onward the normalized error is at
most log squared divided by eight pi. Drop the nonnegative log-log
correction in the existing Lee–Nosal theorem. -/
theorem psi_div_le_log_sq (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ 1 / (8 * Real.pi) * Real.log x ^ 2 := by
  have hx0 : 0 < x := by linarith only [hx]
  have hl :=
    (Real.le_log_iff_exp_le hx0).mpr (by linarith only [hx, Real.exp_one_lt_d9] : Real.exp 1 ≤ x)
  refine (Arithmetic.psi_lee_nosal_of_RH hRH hx).trans ?_
  rw [one_div, inv_mul_eq_div, sq]
  exact
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.log_nonneg hl)) (zero_le_one.trans hl))
      (mul_nonneg (by norm_num only) Real.pi_pos.le)

/-- On the whole half-line from one, RH gives a uniform majorant
consisting of the square root of two and the logarithmic term. Split at
101, using the unconditional initial interval and then Lee–Nosal. -/
theorem psi_div_global (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ Real.sqrt 2 + 1 / (8 * Real.pi) * Real.log x ^ 2 := by
  rcases lt_or_ge x 101 with h | h
  · have hp := mul_pos (by norm_num only : (0 : ℝ) < 8) Real.pi_pos
    exact
      (Arithmetic.psi_error_le_sqrt_two_initial hx h).trans
        (le_add_of_nonneg_right (mul_nonneg (one_div_pos.mpr hp).le (sq_nonneg _)))
  exact (psi_div_le_log_sq hRH h).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))

/-- At nonnegative logarithmic position y on the line one half plus a,
the signal norm equals the normalized error at exp y times exp of minus
a y. Isolate the square root using the exponential addition law. -/
theorem psiSignal_norm {y : ℝ} (hy : 0 ≤ y) (a : ℝ) :
    ‖psiSignal (1 / 2 + a) y‖ =
      |Chebyshev.psi (Real.exp y) - Real.exp y| / Real.sqrt (Real.exp y) * Real.exp (-(a * y)) := by
  rw [psiSignal, Complex.norm_real, Real.norm_eq_abs, psiProfile, Set.indicator_of_mem hy,
    psiDamped, abs_mul, abs_of_pos (Real.exp_pos _), Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, div_eq_mul_inv _ (Real.exp _), ←
    Real.exp_neg, mul_assoc, ← Real.exp_add,
    show -((1 / 2 + a) * y) = -(y * (1 / 2)) + -(a * y) by ring]

/-- At a negative log position the damped signal vanishes by definition.
This reduces the integral norm to the positive half-line. -/
theorem psiSignal_zero {y : ℝ} (hy : y < 0) (b : ℝ) : psiSignal b y = 0 := by
  rw [psiSignal, psiProfile, Set.indicator_of_notMem (not_le.mpr hy), Complex.ofReal_zero]

/-- The exponential with positive decay rate a is integrable on
the positive ray with integral one over a. Specialize the power
integral at exponent zero for the constant term in the estimate. -/
private theorem psi_gamma_zero {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun y : ℝ => Real.exp (-(a * y))) (Set.Ioi 0) ∧
      (∫ y : ℝ in Set.Ioi 0, Real.exp (-(a * y))) = 1 / a := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num only : (-1 : ℝ) < 0) zero_lt_one ha
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one ha
  simpa only [Real.rpow_zero, Real.rpow_one, one_mul, neg_mul, sub_self, Real.Gamma_one,
    mul_one] using And.intro hi he

/-- The product of the squared coordinate with the exponential with
positive decay a is integrable over the positive ray, with integral
twice the cube of the reciprocal of a. Evaluate Gamma at three. -/
private theorem psi_gamma_sq {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun y : ℝ => y ^ 2 * Real.exp (-(a * y))) (Set.Ioi 0) ∧
      (∫ y : ℝ in Set.Ioi 0, y ^ 2 * Real.exp (-(a * y))) = (1 / a) ^ 3 * 2 := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num only : (-1 : ℝ) < 2) zero_lt_one ha
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num only : (0 : ℝ) < 3) ha
  have hg := Real.Gamma_nat_eq_factorial 2
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one] at hg
  rw [show (3 : ℝ) - 1 = 2 by ring, show (3 : ℝ) = ↑(3 : ℕ) by norm_num only [Nat.cast_ofNat],
    Real.rpow_natCast] at he
  simpa only [Real.rpow_two, Real.rpow_one, neg_mul, Nat.cast_ofNat, hg] using And.intro hi he

/-- The integral norm of the full signal equals its integral norm over
positive positions for every real part. Use the extension by zero and
remove the singleton at the origin. -/
theorem psiSignal_norm_integral (b : ℝ) :
    (∫ y : ℝ, ‖psiSignal b y‖) = ∫ y : ℝ in Set.Ioi 0, ‖psiSignal b y‖ := by
  rw [← MeasureTheory.integral_Ici_eq_integral_Ioi, ←
    MeasureTheory.integral_indicator measurableSet_Ici]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  rcases lt_or_ge y 0 with h | h
  · simp only [Set.indicator_of_notMem (show y ∉ Set.Ici (0 : ℝ) from not_le.mpr h),
      psiSignal_zero h, norm_zero]
  · rw [Set.indicator_of_mem h]

/-- Define an elementary upper bound on the integral norm of the
damped signal at distance a from the critical line. The two terms are
the integrated constant and the integrated logarithmic square. -/
noncomputable def psiDampingBound (a : ℝ) : ℝ :=
  Real.sqrt 2 * (1 / a) + 1 / (4 * Real.pi) * (1 / a) ^ 3

/-- For a positive distance from the critical line the integral bound
is positive, since both of its terms are positive. This allows division
in the choice of the number of correlation steps. -/
theorem psiDampingBound_pos {a : ℝ} (ha : 0 < a) : 0 < psiDampingBound a := by
  have h := one_div_pos.mpr ha
  exact
    add_pos (mul_pos (Real.sqrt_pos.mpr two_pos) h)
      (mul_pos (one_div_pos.mpr (mul_pos (by norm_num only) Real.pi_pos)) (pow_pos h 3))

/-- For every positive a, integrate the elementary majorant on the
positive half-line. The resulting value is the explicit damping bound,
since the Gamma factors at one and three are one and two. -/
private theorem psi_damping_majorant {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn
        (fun y : ℝ =>
          Real.sqrt 2 * Real.exp (-(a * y)) + 1 / (8 * Real.pi) * (y ^ 2 * Real.exp (-(a * y))))
        (Set.Ioi 0) ∧
      (∫ y : ℝ in Set.Ioi 0,
          Real.sqrt 2 * Real.exp (-(a * y)) + 1 / (8 * Real.pi) * (y ^ 2 * Real.exp (-(a * y)))) =
        psiDampingBound a := by
  obtain ⟨h₀, he₀⟩ := psi_gamma_zero ha
  obtain ⟨h₂, he₂⟩ := psi_gamma_sq ha
  have hf := MeasureTheory.Integrable.const_mul h₀ (Real.sqrt 2)
  have hg := MeasureTheory.Integrable.const_mul h₂ (1 / (8 * Real.pi))
  refine ⟨hf.add hg, ?_⟩
  rw [MeasureTheory.integral_add hf hg, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, he₀, he₂, psiDampingBound]
  ring

/-- At every positive distance a from the critical line under RH the
integral norm of the signal is at most sqrt two over a plus the inverse
cube of a divided by four pi. Integrate the initial and logarithmic
bounds on the log axis. This eliminates prime values from the cutoff. -/
theorem psiSignal_integral_le (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) :
    (∫ y : ℝ, ‖psiSignal (1 / 2 + a) y‖) ≤ psiDampingBound a := by
  obtain ⟨hi, he⟩ := psi_damping_majorant ha
  have hb := lt_add_of_pos_right (1 / 2 : ℝ) ha
  rw [psiSignal_norm_integral, ← he]
  refine
    MeasureTheory.setIntegral_mono_on (psiSignal_integrable hRH hb).norm.integrableOn hi
      measurableSet_Ioi fun y hy => ?_
  have hy0 := (Set.mem_Ioi.mp hy).le
  have h := psi_div_global hRH (Real.one_le_exp_iff.mpr hy0)
  rw [Real.log_exp] at h
  rw [psiSignal_norm hy0, ← mul_assoc (1 / (8 * Real.pi)), ← add_mul]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- For a positive distance a and a smooth weight, use half the log
of one plus sixteen times its Fourier moment times the squared integral
bound. This number controls the initial loss for any uniform bound
at least one and uses no point values of psi. -/
noncomputable def psiLogLoss (a : ℝ) (w : ContDiffBump (0 : ℝ)) : ℝ :=
  Real.log (1 + 16 * psiMoment (FourierTransform.fourier (psiWeight w)) 0 * psiDampingBound a ^ 2) /
    2

/-- The logarithmic loss is nonnegative, since the absolute first
moment and squared integral bound are nonnegative. This justifies
the real logarithm in the index calculation. -/
theorem psiLogLoss_nonneg (a : ℝ) (w : ContDiffBump (0 : ℝ)) : 0 ≤ psiLogLoss a w := by
  have h := psiMoment_nonneg (FourierTransform.fourier (psiWeight w)) 0
  exact
    div_nonneg
      (Real.log_nonneg
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num only) h) (sq_nonneg _))))
      zero_le_two

/-- The chosen logarithmic loss absorbs the moment condition whenever
M is at least one. Exponentiate its definition and compare the positive
result with the same expression multiplied by M squared. -/
theorem psiLogLoss_spec (a : ℝ) (w : ContDiffBump (0 : ℝ)) {M : ℝ} (hm : 1 ≤ M) :
    16 * psiMoment (FourierTransform.fourier (psiWeight w)) 0 * psiDampingBound a ^ 2 ≤
      M ^ 2 * Real.exp (2 * psiLogLoss a w) := by
  let D := 16 * psiMoment (FourierTransform.fourier (psiWeight w)) 0 * psiDampingBound a ^ 2
  have hd : 0 ≤ D := mul_nonneg (mul_nonneg (by norm_num only) (psiMoment_nonneg _ _)) (sq_nonneg _)
  have hp := add_pos_of_pos_of_nonneg one_pos hd
  rw [psiLogLoss, mul_div_cancel₀ _ two_ne_zero, Real.exp_log hp]
  exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left hp.le (one_le_pow₀ hm))

/-- For nonnegative H and positive precision parameter p, choose a
natural index by rounding log of one plus pH divided by log of four
thirds upwards. The geometric error in the exponent is then at most
the reciprocal of p. -/
noncomputable def psiDepth (p H : ℝ) : ℕ :=
  ⌈Real.log (1 + p * H) / Real.log (4 / 3)⌉₊

/-- For positive p and nonnegative H the dyadic correlation index
forces the power of four thirds to be at least one plus pH. Multiply
the ceiling bound by the positive logarithm and exponentiate. -/
theorem psiDepth_pow {p H : ℝ} (hp : 0 < p) (hh : 0 ≤ H) :
    1 + p * H ≤ (4 / 3 : ℝ) ^ psiDepth p H := by
  have hq := Real.log_pos (by norm_num only : (1 : ℝ) < 4 / 3)
  have hc : Real.log (1 + p * H) / Real.log (4 / 3) ≤ (psiDepth p H : ℝ) := Nat.le_ceil _
  have he := Real.exp_le_exp.mpr ((div_le_iff₀ hq).mp hc)
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num only : (0 : ℝ) < 4 / 3),
    Real.exp_log (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp.le hh))] at he
  exact he

/-- For nonnegative loss and positive precision, the residual exponent
at the chosen index is at most one over the precision parameter. Use
the preceding power estimate and invert the positive ratio. -/
theorem psiDepth_spec {p H : ℝ} (hp : 0 < p) (hh : 0 ≤ H) :
    (3 / 4 : ℝ) ^ psiDepth p H * H ≤ 1 / p := by
  have hq := pow_pos (by norm_num only : (0 : ℝ) < 4 / 3) (psiDepth p H)
  rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num only, inv_pow, inv_mul_eq_div,
    div_le_div_iff₀ hq hp]
  linarith only [psiDepth_pow hp hh]

/-- At positive precision p and positive distance a, take the mass root
of the smooth spectrum at the finite index determined by p and its
logarithmic loss. The formula uses zeta, the weight and real integrals,
independently of any unknown exponent for the error of psi. -/
noncomputable def psiSpectralBound (a p : ℝ) (w : ContDiffBump (0 : ℝ)) : ℝ :=
  psiMassRoot (psiSpectrum (1 / 2 + a) w) (psiDepth p (psiLogLoss a w))

/-- At every index the selected mass root is nonnegative. This permits
multiplication by larger external bounds in the pointwise comparison. -/
theorem psiSpectralBound_nonneg (a p : ℝ) (w : ContDiffBump (0 : ℝ)) :
    0 ≤ psiSpectralBound a p w := by exact psiMassRoot_nonneg _ _

/-- If the damped signal is bounded by M at least one, then under RH
for positive a and p the finite spectral bound is at most M times exp
of one over p. Use the explicit integral estimate and the index chosen
from the Fourier moment to discharge the two quantitative conditions. -/
theorem psiSpectralBound_le (hRH : RiemannHypothesis) {a p M : ℝ} (ha : 0 < a) (hp : 0 < p)
    (w : ContDiffBump (0 : ℝ)) (hm : 1 ≤ M) (hu : ∀ y, ‖psiSignal (1 / 2 + a) y‖ ≤ M) :
    psiSpectralBound a p w ≤ M * Real.exp (1 / p) := by
  have hm0 := zero_lt_one.trans_le hm
  have he :=
    psiSpectrum_root_le_exp hRH (lt_add_of_pos_right _ ha) w hm0 (psiDampingBound_pos ha) hu
      (psiSignal_integral_le hRH ha) (psiLogLoss_spec a w hm) (psiDepth p (psiLogLoss a w))
  exact
    he.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (psiDepth_spec hp (psiLogLoss_nonneg a w)))
        hm0.le)

/-- For every real x at least two and positive r at most x, under RH
the absolute error is bounded by r plus exp c times the square root of
x+r times the selected finite spectral bound. Take the chosen index in
the pointwise estimate. Positive precision is needed only for the reverse. -/
theorem psi_error_spectral (hRH : RiemannHypothesis) {x r c : ℝ} (hx : 2 ≤ x) (hr : 0 < r)
    (hrx : r ≤ x) (hc : 0 < c) (p : ℝ) :
    |Chebyshev.psi x - x| ≤
      r +
        Real.exp c * Real.sqrt (x + r) *
          psiSpectralBound (c / Real.log (x + r)) p (psiLogWindow (two_pos.trans_le hx) hr) := by
  exact
    psi_error_smooth hRH hx hr hrx hc
      (psiDepth p (psiLogLoss (c / Real.log (x + r)) (psiLogWindow (two_pos.trans_le hx) hr)))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
