/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.PoissonFactors
import PseudoPrime.AnalyticNumberTheory.RiemannXi.LogDerivZeta
import PseudoPrime.AnalyticNumberTheory.Gamma.ComplexDigammaLogUpper
import PseudoPrime.AnalyticNumberTheory.DirichletL.EulerRatioGap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Explicit bounds for the horizontal Poisson mass -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- At height |t| ≥ 1 the real part of the pole term on
the line 1+r is at most one half. At all heights the same
term is at most 1/r by positivity of the imaginary square. -/
private theorem shifted_pole_bounds {r : ℝ} (hr : 0 < r) (t : ℝ) :
    r / (r ^ 2 + t ^ 2) ≤ r⁻¹ ∧ (1 ≤ |t| → r / (r ^ 2 + t ^ 2) ≤ 1 / 2) := by
  have hd := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg t)
  constructor
  · rw [← one_div, div_le_div_iff₀ hd hr]
    linarith only [sq_nonneg t]
  · intro ht
    have h := pow_le_pow_left₀ zero_le_one ht 2
    rw [sq_abs, one_pow] at h
    rw [div_le_div_iff₀ hd zero_lt_two]
    linarith only [h, sq_nonneg (r - 1)]

/-- At displacement 1/2 + r, for 0 < r ≤ 1, the zeta term
is at most the reciprocal gap. Specialize the Dirichlet bound
to the unique character modulo one. -/
private theorem shifted_zeta_le {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1) (t : ℝ) :
    (logDeriv riemannZeta (horizontalPoint (1 / 2 + r) t)).re ≤ r⁻¹ := by
  have he := DirichletL.norm_L_logDeriv_le_inv_gap (1 : DirichletCharacter ℂ 1) hr h1 t
  rw [DirichletCharacter.LFunction_modOne_eq] at he
  rw [horizontalPoint, show (1 / 2 : ℝ) + (1 / 2 + r) = 1 + r from by ring]
  exact (Complex.re_le_norm _).trans he

/-- In the strip 1 ≤ Re s ≤ 2, the shifted gamma argument has
real part at least one half and norm at most |Im s| + 2.
These inequalities give the required logarithmic bound. -/
private theorem shifted_digamma_le {s : ℂ} (hl : 1 ≤ s.re) (hu : s.re ≤ 2) :
    (Complex.digamma (s / 2 + 1)).re ≤ Real.log (|s.im| + 2) := by
  have hs : 1 / 2 ≤ (s / 2 + 1).re := by
    rw [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
    linarith only [hl]
  have hp := (show (0 : ℝ) < 1 / 2 from by norm_num only).trans_le (hs.trans (Complex.re_le_norm _))
  refine
    (Gamma.re_digamma_le_log hs).trans
      (Real.log_le_log hp ((Complex.norm_le_abs_re_add_abs_im _).trans ?_))
  rw [abs_of_nonneg (by linarith only [hs] : 0 ≤ (s / 2 + 1).re), Complex.add_re,
    Complex.div_ofNat_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero,
    Complex.div_ofNat_im, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two]
  linarith only [hu, abs_nonneg s.im]

/-- In the same strip, the real part of the pole term has the
Cauchy kernel form after subtracting one from the argument. -/
private theorem shifted_pole_eq {s : ℂ} {r : ℝ} (he : s.re = 1 + r) :
    (1 / (s - 1)).re = r / (r ^ 2 + s.im ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, sub_zero, he, add_sub_cancel_left, sq, sq]

/-- A lower bound of one for the real logarithm of pi follows by
comparing pi with the certified upper bound for exp(1). -/
private theorem one_le_log_pi : 1 ≤ Real.log Real.pi := by
  rw [Real.le_log_iff_exp_le Real.pi_pos]
  linarith only [Real.exp_one_lt_d9, Real.pi_gt_three]

/-- For 0 < r ≤ 1 and every height the real logarithmic derivative
at 1 + r is bounded by the real pole term, the reciprocal gap and
half a logarithm. Retain the negative constant from the pi factor. -/
theorem shifted_logDeriv_re_le {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1) (t : ℝ) :
    (logDeriv riemannXi (horizontalPoint (1 / 2 + r) t)).re ≤
      r / (r ^ 2 + t ^ 2) + r⁻¹ + (Real.log (|t| + 2) - 1) / 2 := by
  have he : (horizontalPoint (1 / 2 + r) t).re = 1 + r := by
    rw [horizontalPoint_re]
    ring
  have hl : 1 < (horizontalPoint (1 / 2 + r) t).re := by linarith only [he, hr]
  have hd := shifted_digamma_le hl.le (by linarith only [he, h1])
  rw [horizontalPoint_im] at hd
  rw [logDeriv_eq_pole_gamma_zeta_of_one_lt_re hl, Complex.add_re, Complex.add_re, Complex.sub_re,
    shifted_pole_eq he, horizontalPoint_im, Complex.div_ofNat_re, Complex.div_ofNat_re,
    Complex.log_re, Complex.norm_of_nonneg Real.pi_pos.le]
  linarith only [one_le_log_pi, hd, shifted_zeta_le hr h1 t]

/-- Above unit height the pole costs at most one half, absorbed by
the constant in the shifted estimate. Multiply by the displacement
to estimate the final mass used for radial recovery. -/
theorem poissonMass_shift_le {r t : ℝ} (hr : 0 < r) (h1 : r ≤ 1) (ht : 1 ≤ |t|) :
    poissonMass (1 / 2 + r) t ≤ (1 / 2 + r) * (r⁻¹ + Real.log (|t| + 2) / 2) := by
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hr])
  exact (shifted_logDeriv_re_le hr h1 t).trans (by linarith only [(shifted_pole_bounds hr t).2 ht])

/-- At heights up to one the mass at displacement one is at most
five. Use the half-gap line and the tangent bound for the logarithm. -/
theorem poissonMass_one_le {t : ℝ} (ht : |t| ≤ 1) : poissonMass 1 t ≤ 5 := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num only
  have he := shifted_logDeriv_re_le hp (by norm_num only) t
  have hs := (shifted_pole_bounds hp t).1
  have hl := Real.log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos (abs_nonneg t) zero_lt_two)
  norm_num only at he hs
  rw [poissonMass, one_mul]
  linarith only [he, hs, hl, ht]

/-- The optimal gap for a fixed logarithmic height Y ≥ 9 is
the reciprocal of its square root. It is positive and at most one,
so that the Euler-ratio estimate is valid at this gap. -/
private theorem gap_mem {Y : ℝ} (hY : 9 ≤ Y) : 0 < (Real.sqrt Y)⁻¹ ∧ (Real.sqrt Y)⁻¹ ≤ 1 := by
  have hy : 3 ≤ Real.sqrt Y := by
    rw [Real.le_sqrt (by norm_num only) (by linarith only [hY])]
    linarith only [hY]
  have hp : 0 < Real.sqrt Y := by linarith only [hy]
  exact ⟨inv_pos.mpr hp, (inv_le_one₀ hp).mpr (by linarith only [hy])⟩

/-- The optimized elementary majorant simplifies to a square.
Use the two cancellations for the square root and its inverse. -/
private theorem optimized_mass_eq {Y : ℝ} (hY : 9 ≤ Y) :
    (1 / 2 + (Real.sqrt Y)⁻¹) * (((Real.sqrt Y)⁻¹)⁻¹ + Y / 2) = (Real.sqrt Y + 2) ^ 2 / 4 := by
  have hp := Real.sqrt_pos_of_pos (show 0 < Y from by linarith only [hY])
  have he := inv_mul_cancel₀ hp.ne'
  have hs := Real.sq_sqrt (show 0 ≤ Y from by linarith only [hY])
  have hg : (Real.sqrt Y)⁻¹ * Y = Real.sqrt Y := by
    exact
      (congrArg (fun x : ℝ => (Real.sqrt Y)⁻¹ * x) hs.symm).trans
        (by rw [sq, ← mul_assoc, he, one_mul])
  rw [inv_inv]
  linarith only [he, hg, hs]

/-- Whenever log(|t| + 2) ≤ Y with Y ≥ 9, the Poisson mass at
displacement 1/2 is at most (√Y + 2)²/4 under RH. Increase the
displacement to one at low heights and to 1/2 + 1/√Y elsewhere.
This bound is explicit and uniform in the height. -/
theorem poissonMass_half_le (hRH : RiemannHypothesis) {Y t : ℝ} (hY : 9 ≤ Y)
    (ht : Real.log (|t| + 2) ≤ Y) : poissonMass (1 / 2) t ≤ (Real.sqrt Y + 2) ^ 2 / 4 := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num only
  rcases le_total |t| 1 with hl | hl
  · refine
      (poissonMass_mono hRH hh (by norm_num only : (1 / 2 : ℝ) ≤ 1) t).trans
        ((poissonMass_one_le hl).trans ?_)
    have hy : 3 ≤ Real.sqrt Y := by
      rw [Real.le_sqrt (by norm_num only) (by linarith only [hY])]
      linarith only [hY]
    nlinarith only [hy]
  · obtain ⟨hp, hu⟩ := gap_mem hY
    refine
      (poissonMass_mono hRH hh (le_add_of_nonneg_right hp.le) t).trans
        ((poissonMass_shift_le hp hu hl).trans ?_)
    rw [← optimized_mass_eq hY]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht]) (add_nonneg hh.le hp.le)

end PseudoPrime.AnalyticNumberTheory.RiemannXi
