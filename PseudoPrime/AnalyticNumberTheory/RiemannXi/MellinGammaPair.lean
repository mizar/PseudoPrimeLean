/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.AnalyticNumberTheory.General.FourierExplicitWeights
public import PseudoPrime.AnalyticNumberTheory.General.MellinCentralGammaIdentity

/-! # Mellin Gamma pair for the Riemann zeta function -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- The single zero shift contributes precisely the real Gamma factor of zeta. -/
theorem zeta_archimedean_factor (s : ℂ) :
    General.archimedeanGammaFactor (fun _ : Fin 1 ↦ (0 : ℂ)) s = Complex.Gammaℝ s := by
  simp only [General.archimedeanGammaFactor, General.archimedeanGammaProduct, Fintype.prod_unique,
    add_zero, Nat.cast_one, Complex.Gammaℝ, neg_div]
  congr 2
  ring

/-- The zeta Gamma pair on a vertical contour, weighted by the Mellin test. -/
noncomputable def zetaGammaPair (g : ℝ → ℂ) (σ : ℝ) : ℂ :=
  (∫ t : ℝ,
      logDeriv Complex.Gammaℝ ((σ : ℂ) + t * Complex.I) *
        mellin (General.logarithmicTestWeight g) ((σ : ℂ) + t * Complex.I)) +
    (∫ t : ℝ,
      star (logDeriv Complex.Gammaℝ ((σ : ℂ) + (-t) * Complex.I)) *
        mellin (General.logarithmicTestWeight g) ((σ : ℂ) + t * Complex.I))

/-- For an even smooth compact test the zeta Gamma pair shifts from
the right contour to the critical line without crossing a pole. -/
theorem zeta_gamma_pair_critical (g : ℝ → ℂ) (he : Function.Even g) (hc : HasCompactSupport g)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) : zetaGammaPair g 2 = zetaGammaPair g (1 / 2) := by
  let κ (_ : Fin 1) : ℂ := 0
  have hκ : ∀ j, 0 ≤ (κ j).re := fun _ ↦ le_refl 0
  have hΓ : General.archimedeanGammaFactor κ = Complex.Gammaℝ := funext zeta_archimedean_factor
  have h :=
    General.gammaMellin_vertical_eq_smooth κ hκ (1 / 2) 2 (by norm_num only) (by norm_num only) g he
      hc hg
  have hd :=
    General.reflectedGammaMellin_vertical_eq_smooth κ hκ (1 / 2) 2 (by norm_num only)
      (by norm_num only) g he hc hg
  rw [hΓ] at h hd
  exact congrArg₂ (· + ·) h hd

/-- On the critical line the reflected Gamma integrand equals the direct term. -/
theorem zeta_gamma_pair_eq_twice (g : ℝ → ℂ) :
    zetaGammaPair g (1 / 2) =
      2 *
        (∫ t : ℝ,
          logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + Complex.I * t) *
            mellin (AnalyticNumberTheory.General.logarithmicTestWeight g)
              (((1 / 2 : ℝ) : ℂ) + Complex.I * t)) := by
  let κ (_ : Fin 1) : ℂ := 0
  have hk : ∀ j, 0 ≤ (κ j).re := fun _ ↦ le_refl 0
  have hΓ : AnalyticNumberTheory.General.archimedeanGammaFactor κ = Complex.Gammaℝ :=
    funext zeta_archimedean_factor
  have hκ : (fun j ↦ star (κ j)) = κ := by
    funext j; simp only [κ, star_zero]
  have h (t : ℝ) :=
    AnalyticNumberTheory.General.star_reflected_archimedeanGamma_logDeriv κ hk (1 / 2) t
      (by norm_num only)
  simp only [hκ, hΓ] at h
  simp only [zetaGammaPair, h, two_mul, mul_comm Complex.I]

end PseudoPrime.AnalyticNumberTheory.RiemannXi
