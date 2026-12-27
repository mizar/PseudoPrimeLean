/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleUnitPrincipal
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevRelativeRH
public import PseudoPrime.LLS.RiemannOneSidedCheckpoint
public import PseudoPrime.Analysis.LogTrapezoidBounds

/-! # Sharp relative-width Chebyshev lower bound under RH -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Above one, the logarithmic trivial-zero series decreases with its argument.
Compare its positive summands termwise using monotonicity of inverse powers. -/
theorem refined_trivial_series_antitone {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    AnalyticNumberTheory.RiemannZeta.riemannZetaLogTrivialZeroSeries y ≤
      AnalyticNumberTheory.RiemannZeta.riemannZetaLogTrivialZeroSeries x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy : 1 < y := hx.trans_le hxy
  have hi : y⁻¹ ≤ x⁻¹ := (inv_le_inv₀ (hx0.trans_le hxy) hx0).mpr hxy
  unfold AnalyticNumberTheory.RiemannZeta.riemannZetaLogTrivialZeroSeries
  apply
    Summable.tsum_le_tsum _ (AnalyticNumberTheory.RiemannZeta.summable_logTrivialZeroTerm hy)
      (AnalyticNumberTheory.RiemannZeta.summable_logTrivialZeroTerm hx)
  intro k
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num only) (sq_nonneg _))
  exact pow_le_pow_left₀ (inv_nonneg.mpr (hx0.trans_le hxy).le) hi _

/-- For a positive relative width at most `H ≤ 1/2`, bound its logarithmic width
below by `h` and above by `h / (1 - h/(2-H))`. Use the logarithmic trapezoid bound. -/
theorem refined_log_window {h H : ℝ} (hh : 0 < h) (hhH : h ≤ H) (hH : H ≤ 1 / 2) :
    h ≤ Real.log (1 / (1 - h)) ∧ Real.log (1 / (1 - h)) ≤ h / (1 - h / (2 - H)) := by
  have hh1 : h < 1 := by linarith only [hhH, hH]
  have hd : 0 < 1 - h := sub_pos.mpr hh1
  have hH2 : 0 < 2 - H := by linarith only [hH]
  have hden : 0 < 1 - h / (2 - H) := by
    have hh' : h / (2 - H) < 1 := (div_lt_one hH2).mpr (by linarith only [hhH, hH])
    linarith only [hh']
  have hl := Real.log_le_sub_one_of_pos hd
  have ht := Analysis.logTrapezoidError_nonneg (div_nonneg hh.le hd.le)
  have he : 1 + h / (1 - h) = 1 / (1 - h) := by
    rw [eq_div_iff hd.ne', add_mul, div_mul_cancel₀ _ hd.ne', one_mul, sub_add_cancel]
  rw [Analysis.logTrapezoidError, he] at ht
  rw [Real.log_div (by norm_num only : (1 : ℝ) ≠ 0) hd.ne', Real.log_one, zero_sub] at ht ⊢
  constructor
  · linarith only [hl]
  · have hab : h * (2 - h) / (2 * (1 - h)) ≤ h / (1 - h / (2 - H)) := by
      apply (div_le_div_iff₀ (mul_pos (by norm_num only) hd) hden).mpr
      have heq : 1 - h / (2 - H) = (2 - H - h) / (2 - H) := by rw [sub_div, div_self hH2.ne']
      rw [heq, ← mul_div_assoc]
      apply (div_le_iff₀ hH2).mpr
      have hk := mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hhH)
      nlinarith only [hk]
    have hu : -Real.log (1 - h) ≤ h * (2 - h) / (2 * (1 - h)) := by
      rw [one_div, inv_inv] at ht
      have hr : ((1 / (1 - h) - (1 - h)) / 2) = h * (2 - h) / (2 * (1 - h)) := by
        rw [eq_div_iff (mul_ne_zero two_ne_zero hd.ne'), ← mul_assoc, div_mul_cancel₀ _ two_ne_zero,
          sub_mul, div_mul_cancel₀ _ hd.ne']
        ring
      rw [← hr]
      simp only [one_div] at ht ⊢
      linarith only [ht]
    exact hu.trans hab

/-- For a relative window above one, pass from a logarithmic secant with
constant loss C to the relative lower bound with the same loss. The logarithmic
width controls the main term and the square-root error in both versions. -/
theorem refined_relative_of_secant {h H t : ℝ} (hh : 0 < h) (hhH : h ≤ H) (hH : H ≤ 1 / 2)
    (ht : 0 ≤ t) (hz : 1 < (1 - h) * t) (C : ℝ)
    (secant :
      ∀ {x y : ℝ},
        1 < x →
          x < y →
          (y - x) / Real.log (y / x) -
              ((231 / 5000 : ℝ) * (Real.sqrt x + Real.sqrt y + 2)) / Real.log (y / x) -
              C ≤
            Chebyshev.psi y) :
    (1 - h / (2 - H)) * t - (231 / 2500 : ℝ) / h * Real.sqrt t - (231 / 2500 : ℝ) / h - C ≤
      Chebyshev.psi t := by
  have hH2 : 0 < 2 - H := by linarith only [hH]
  have hden : 0 < 1 - h / (2 - H) := by
    have hh' : h / (2 - H) < 1 := (div_lt_one hH2).mpr (by linarith only [hhH, hH])
    linarith only [hh']
  let z : ℝ := (1 - h) * t
  have hzt : z ≤ t := by
    dsimp only [z]
    nlinarith only [mul_nonneg hh.le ht]
  have hz' : 1 < z := hz
  have hzt' : z < t := by
    dsimp only [z] at hz' ⊢
    nlinarith only [mul_pos hh (lt_trans zero_lt_one (hz'.trans_le hzt))]
  have hp := secant hz' hzt'
  have hlogeq : Real.log (t / z) = Real.log (1 / (1 - h)) := by
    have ht0 : 0 < t := zero_lt_one.trans (hz'.trans_le hzt)
    dsimp only [z]
    rw [mul_comm (1 - h), ← div_div, div_self ht0.ne']
  rw [hlogeq] at hp
  obtain ⟨hlow, hhigh⟩ := refined_log_window hh hhH hH
  have hlog0 : 0 < Real.log (1 / (1 - h)) := hh.trans_le hlow
  have hmain : (1 - h / (2 - H)) * t ≤ (t - z) / Real.log (1 / (1 - h)) := by
    apply (le_div_iff₀ hlog0).mpr
    have hmul := mul_le_mul_of_nonneg_left hhigh (mul_nonneg hden.le ht)
    have hid : (1 - h / (2 - H)) * t * (h / (1 - h / (2 - H))) = t - z := by
      dsimp only [z]
      rw [mul_right_comm, mul_div_cancel₀ _ hden.ne']
      ring
    exact hmul.trans_eq hid
  have hs := Real.sqrt_le_sqrt hzt
  have hnum :
    (231 / 5000 : ℝ) * (Real.sqrt z + Real.sqrt t + 2) ≤ (231 / 2500 : ℝ) * (Real.sqrt t + 1) := by
    linarith only [hs]
  have hdiv := div_le_div_of_nonneg_right hnum hlog0.le
  have hinv := one_div_le_one_div_of_le hh hlow
  have hcost :=
    mul_le_mul_of_nonneg_left hinv
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 231 / 2500)
        (by linarith only [Real.sqrt_nonneg t] : 0 ≤ Real.sqrt t + 1))
  have hcost' :
    (231 / 5000 : ℝ) * (Real.sqrt z + Real.sqrt t + 2) / Real.log (1 / (1 - h)) ≤
      (231 / 2500 : ℝ) / h * Real.sqrt t + (231 / 2500 : ℝ) / h := by
    have hcost0 :
      (231 / 2500 : ℝ) * (Real.sqrt t + 1) / Real.log (1 / (1 - h)) ≤
        (231 / 2500 : ℝ) * (Real.sqrt t + 1) / h := by
      simpa only [div_eq_mul_inv, one_div, one_mul] using hcost
    have h := hdiv.trans hcost0
    ring_nf at h ⊢
    exact h
  linarith only [hp, hmain, hcost']

end PseudoPrime.PrimeTestBounds.MillerRabin
