/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrivialZeroIntegralBound
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.IntegratedChebyshev

/-! # Signed integrated errors with a fixed retained head -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- An eventual finite-kernel bound after subtracting a fixed complex head
passes to the integrated explicit formula. The head stays inside the left-hand
absolute value, preserving its sign for subsequent one-sided estimates. -/
theorem psi1_signed_of_kernel {a b B : ℝ} (ha : 1 < a) (hab : a < b) (H : ℂ)
    (hbound :
      ∀ᶠ m : ℕ in Filter.atTop,
        ‖(∑
                ρ ∈
                  (riemannZetaZerosInAnyRectangle (unifiedRectangleLower m)
                        (unifiedTauRectangleUpper 2 m)).filter
                    (fun ρ ↦ ¬ρ.re < 0),
                (riemannZetaZeroMultiplicity ρ : ℂ) *
                  (((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1)))) -
              H‖ ≤
          B) :
    |Arithmetic.psiIntegralSum b - Arithmetic.psiIntegralSum a - (b ^ 2 - a ^ 2) / 2 +
          Real.log (2 * Real.pi) * (b - a) +
          H.re| ≤
      B + 1 := by
  classical
  obtain ⟨r, hr, hlim⟩ := psi1_finite_zero_remainder ha hab.le
  have hlim' :=
    (((hlim.sub_const ((b ^ 2 - a ^ 2) / 2)).add_const (Real.log (2 * Real.pi) * (b - a))).add_const
        H.re).abs
  apply le_of_tendsto hlim'
  filter_upwards [hbound] with m hm
  let S :=
    (riemannZetaZerosInAnyRectangle (unifiedRectangleLower m) (unifiedTauRectangleUpper 2 m)).filter
      (fun ρ ↦ ¬ρ.re < 0)
  let f := fun ρ : ℂ ↦
    (riemannZetaZeroMultiplicity ρ : ℂ) * (((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1)))
  have he :
    (∑ ρ ∈ S,
        -(riemannZetaZeroMultiplicity ρ : ℂ) * ((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) /
          (ρ * (ρ + 1))) =
      -(∑ ρ ∈ S, f ρ) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ρ hρ
    dsimp only [f]
    ring
  change
    |((b ^ 2 - a ^ 2) / 2 - Real.log (2 * Real.pi) * (b - a) +
              (∑ ρ ∈ S,
                  -(riemannZetaZeroMultiplicity ρ : ℂ) * ((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) /
                    (ρ * (ρ + 1))).re +
              r) -
            (b ^ 2 - a ^ 2) / 2 +
          Real.log (2 * Real.pi) * (b - a) +
          H.re| ≤
      B + 1
  rw [he, Complex.neg_re]
  have halg :
    (b ^ 2 - a ^ 2) / 2 - Real.log (2 * Real.pi) * (b - a) - (∑ ρ ∈ S, f ρ).re + r -
          (b ^ 2 - a ^ 2) / 2 +
        Real.log (2 * Real.pi) * (b - a) +
        H.re =
      -((∑ ρ ∈ S, f ρ) - H).re + r := by
    rw [Complex.sub_re]
    ring
  change ‖(∑ ρ ∈ S, f ρ) - H‖ ≤ B at hm
  change
    |(b ^ 2 - a ^ 2) / 2 - Real.log (2 * Real.pi) * (b - a) - (∑ ρ ∈ S, f ρ).re + r -
            (b ^ 2 - a ^ 2) / 2 +
          Real.log (2 * Real.pi) * (b - a) +
          H.re| ≤
      B + 1
  rw [halg]
  have hb := (Complex.abs_re_le_norm ((∑ ρ ∈ S, f ρ) - H)).trans hm
  have ht := abs_add_le (-((∑ ρ ∈ S, f ρ) - H).re) r
  rw [abs_neg] at ht
  exact ht.trans (add_le_add hb hr)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
