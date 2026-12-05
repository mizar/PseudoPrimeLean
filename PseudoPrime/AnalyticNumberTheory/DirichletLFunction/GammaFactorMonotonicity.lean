/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.GammaFactorPrefixBounds

/-! # Real-axis monotonicity of the Gamma-factor logarithmic derivative -/

public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- On the positive real line the logarithmic derivative of GammaReal has
real part equal to half digamma at the half-argument minus half log pi. -/
private theorem re_logDeriv_GammaReal_eq {s : ℝ} (hs : 0 < s) :
    (logDeriv Complex.Gammaℝ (s : ℂ)).re =
      -(Real.log Real.pi) / 2 + (Complex.digamma ((s / 2 : ℝ) : ℂ)).re / 2 := by
  have h := half_add_ne_neg_nat_of_re_pos (show 0 < (s : ℂ).re from hs) (a := 0) le_rfl
  simp only [Complex.ofReal_zero, add_zero] at h
  rw [logDeriv_Gammaℝ_of_half_ne_neg_nat h, ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_div]
  simp only [Complex.add_re, Complex.div_ofReal_re, Complex.neg_re, Complex.log_re,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

/-- The real part of the GammaReal logarithmic derivative increases on the
positive real axis, by the nonnegative digamma difference series. -/
private theorem re_logDeriv_GammaReal_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (logDeriv Complex.Gammaℝ (s : ℂ)).re ≤ (logDeriv Complex.Gammaℝ (t : ℂ)).re := by
  rw [re_logDeriv_GammaReal_eq hs, re_logDeriv_GammaReal_eq (hs.trans_le hst)]
  have h :=
    Gamma.real_digamma_difference_ge_prefix (a := s / 2) (r := t / 2) (by linarith only [hs])
      (by linarith only [hst]) 0
  simp only [Finset.sum_range_zero] at h
  linarith only [h]

/-- With a fixed Dirichlet character, the real Gamma-factor logarithmic
derivative is nondecreasing on the positive real axis. The parity fixes the
same shift at both points, so the GammaReal monotonicity compares them directly. -/
theorem re_gammaLogDeriv_mono {q : ℕ} (χ : DirichletCharacter ℂ q) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) : (logDeriv χ.gammaFactor (s : ℂ)).re ≤ (logDeriv χ.gammaFactor (t : ℂ)).re := by
  rcases χ.even_or_odd with he | ho
  · have hf : χ.gammaFactor = Complex.Gammaℝ := funext he.gammaFactor_def
    rw [hf]
    exact re_logDeriv_GammaReal_mono hs hst
  · have hf : χ.gammaFactor = Complex.Gammaℝ ∘ (fun z : ℂ ↦ z + 1) := funext ho.gammaFactor_def
    have hshift {r : ℝ} (hr : 0 < r) :
      logDeriv χ.gammaFactor (r : ℂ) = logDeriv Complex.Gammaℝ ((r + 1 : ℝ) : ℂ) := by
      rw [hf, Complex.ofReal_add, Complex.ofReal_one, logDeriv_comp]
      · simp only [deriv_add_const, deriv_id'', mul_one]
      · have hΓ : (1 : DirichletCharacter ℂ 1).gammaFactor = Complex.Gammaℝ :=
          funext principal_modulus_one_even.gammaFactor_def
        rw [← hΓ]
        exact
          (analyticAt_gammaFactor_of_re_pos _
              (by
                simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
                linarith only [hr])).differentiableAt
      · exact differentiableAt_id.add_const 1
    rw [hshift hs, hshift (hs.trans_le hst)]
    exact re_logDeriv_GammaReal_mono (by linarith only [hs]) (by linarith only [hst])

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
