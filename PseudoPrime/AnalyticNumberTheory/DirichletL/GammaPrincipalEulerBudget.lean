/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.GammaFactorVerticalGrowth

/-! # Principal Euler budgets for signed primitive Gamma zero masses -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-- Input: an even character and a positive real argument.
Claim: its real Gamma logarithmic derivative is (Re digamma(sigma/2)-log pi)/2.
Proof: use the regular-point Gamma formula and take real parts.
Role: transport rational digamma bounds to the actual character Gamma factor. -/
theorem re_gammaFactor_even {q : ℕ} {χ : DirichletCharacter ℂ q} (he : χ.Even) {σ : ℝ}
    (hs : 0 < σ) :
    (logDeriv χ.gammaFactor (σ : ℂ)).re =
      ((Complex.digamma ((σ / 2 : ℝ) : ℂ)).re - Real.log Real.pi) / 2 := by
  have hh : ∀ m : ℕ, (σ : ℂ) / 2 ≠ -(m : ℂ) := by
    simpa only [Complex.ofReal_zero, add_zero] using
      half_add_ne_neg_nat_of_re_pos hs (le_refl (0 : ℝ))
  rw [gammaLogDeriv_even_eq_digamma he hh]
  rw [show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) from (Complex.ofReal_div σ 2).symm]
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, Complex.log_re,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  ring

end PseudoPrime.AnalyticNumberTheory.DirichletL
