/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.LogDerivGammaFactor
import PseudoPrime.AnalyticNumberTheory.General.GenusConvergence
import PseudoPrime.AnalyticNumberTheory.RiemannXi.CenteredHadamard
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.GammaFactorVerticalGrowth

/-! # The pole and height terms in the zeta logarithmic derivative -/

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- To the right of one, the real xi logarithmic derivative centered at
zero is nonnegative. In the absolutely convergent Hadamard sum, the
zero real parts lie in `[0, 1]`, so both reciprocal kernels are nonnegative. -/
public theorem centered_logDeriv_nonneg_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    0 ≤ (logDeriv riemannXi s - logDeriv riemannXi 0).re := by
  have h0 : riemannXi 0 ≠ 0 := by
    rw [riemannXi_zero]; norm_num only
  obtain ⟨C, hC, hg⟩ :=
    General.exists_exp_bound_of_orderAtMostOne differentiable_riemannXi.continuous
      hasOrderAtMostOne_riemannXi (show (1 : ℝ) < 3 / 2 by norm_num only)
  have hr₀ : (0 : ℝ) ≤ 3 / 2 := by norm_num only
  have hr₂ : (3 / 2 : ℝ) < 2 := by norm_num only
  have hsum :=
    General.summable_genusTerms_of_entireGrowth differentiable_riemannXi h0 hC hr₀ hr₂ hg s
  rw [General.centered_logDeriv_eq_genusSum differentiable_riemannXi h0 hC hr₀ hr₂ hg
      (riemannXi_ne_zero_of_one_lt_re hs) hsum,
    Complex.re_tsum hsum]
  apply tsum_nonneg
  intro ρ
  by_cases hz : riemannXi ρ = 0
  · have hρ₀ := riemannXi_zero_re_nonneg hz
    have hρ₁ := riemannXi_zero_re_le_one hz
    have h₁ : 0 ≤ (1 / (s - ρ)).re := by
      rw [one_div, Complex.inv_re, Complex.sub_re]
      exact div_nonneg (sub_nonneg.mpr (hρ₁.trans hs.le)) (Complex.normSq_nonneg _)
    have h₂ : 0 ≤ (1 / ρ).re := by
      rw [one_div, Complex.inv_re]
      exact div_nonneg hρ₀ (Complex.normSq_nonneg _)
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.add_re]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg h₁ h₂)
  · have horder : analyticOrderNatAt riemannXi ρ = 0 := by
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hz), ENat.toNat_zero]
    rw [horder, Nat.cast_zero, zero_mul, Complex.zero_re]

/-- In `1 < Re s ≤ 2`, bound the negative real zeta logarithmic derivative
by the real part of `1 / (s - 1)` and a logarithmic height term. The xi
zero sum has the sign needed to discard it, and the gamma derivative
supplies the height dependence. -/
public theorem neg_re_logDeriv_zeta_le_pole_log {s : ℂ} (hs : 1 < s.re) (h₂ : s.re ≤ 2) :
    -(logDeriv riemannZeta s).re ≤
      (1 / (s - 1)).re + 1 + 54 * (Real.log (2 * |s.im| + 2) + 1) + ‖logDeriv riemannXi 0‖ := by
  have hx := centered_logDeriv_nonneg_of_one_lt hs
  rw [Complex.sub_re, logDeriv_eq_poles_gamma_zeta_of_re_gt_one hs] at hx
  simp only [Complex.add_re] at hx
  have hcenter := Complex.re_le_norm (-logDeriv riemannXi 0)
  rw [norm_neg, Complex.neg_re] at hcenter
  have hγ :=
    (Complex.re_le_norm _).trans
      (DirichletLFunction.gammaLogDeriv_wide_strip_bound (1 : DirichletCharacter ℂ 1)
        ((by norm_num only : (3 / 4 : ℝ) ≤ 1).trans hs.le) h₂)
  have hs₀ : 0 < ‖s‖ := (zero_lt_one.trans hs).trans_le (Complex.re_le_norm s)
  have hn : (1 / s).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_one]
    exact
      (div_le_iff₀ hs₀).mpr
        (by
          rw [one_mul]; exact hs.le.trans (Complex.re_le_norm s))
  linarith only [hx, hcenter, hγ, hn]

end PseudoPrime.AnalyticNumberTheory.RiemannXi
