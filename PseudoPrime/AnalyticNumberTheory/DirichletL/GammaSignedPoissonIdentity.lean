/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.GammaResolventZeroMass

/-! # Exact signed Gamma Poisson decomposition -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-- For a primitive nonprincipal character under individual RH, the Poisson
sum to the right of one is exactly the conductor term plus the signed Gamma
and ordinary logarithmic derivatives. No absolute-value estimate is taken.
This node identity is used before combining the signed resolvent coefficients. -/
theorem poissonSum_eq_signedOrdinary_RH {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    (∑' ρ : ℂ,
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
          ((σ - 1 / 2) / Complex.normSq ((σ : ℂ) - ρ))) =
      Real.log q / 2 + (logDeriv χ.gammaFactor (σ : ℂ)).re + (logDeriv χ.LFunction (σ : ℂ)).re := by
  have hr : 0 < (σ : ℂ).re := by simpa only [Complex.ofReal_re] using zero_lt_one.trans hσ
  have hs : 1 / 2 < (σ : ℂ).re := by
    simp only [Complex.ofReal_re]
    linarith only [hσ]
  have he := (hasSum_completed_poisson hq hRH hp hne hinv hs).tsum_eq
  simp only [Complex.ofReal_re] at he
  have hd :=
    L_logDeriv_sub_gamma_of_regular hne (completed_ne_zero_of_one_le_re hne hσ.le)
      (gammaFactor_ne_zero_of_re_pos χ hr) (analyticAt_gammaFactor_of_re_pos χ hr).differentiableAt
  have hf :
    logDeriv χ.completedLFunction (σ : ℂ) =
      logDeriv χ.LFunction (σ : ℂ) + logDeriv χ.gammaFactor (σ : ℂ) := by
    rw [hd]
    ring
  rw [he, hf, Complex.add_re]
  ring

end PseudoPrime.AnalyticNumberTheory.DirichletL
