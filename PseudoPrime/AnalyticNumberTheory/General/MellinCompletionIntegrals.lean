/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.General.MellinDualArithmetic
public import PseudoPrime.AnalyticNumberTheory.General.CompletedProductBounds

/-!
# Mellin integrals of completion factors

Mellin inversion evaluates constant conductor contributions. The completion
product rule separates the non-arithmetic and ordinary logarithmic derivatives,
with integrability of the remainder derived from the two known integrals.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.General

/-- For an even smooth compact test, its Mellin transform on any vertical line
has normalized integral g(0). Evaluate the proved Mellin inversion at one.
This is the mass identity for height-independent terms in the explicit formula. -/
theorem normalized_mellin_integral (g : ℝ → ℂ) (he : ∀ u : ℝ, g (-u) = g u)
    (hc : HasCompactSupport g) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (σ : ℝ) :
    (1 / (2 * Real.pi) : ℝ) •
        (∫ T : ℝ, mellin (logarithmicTestWeight g) ((σ : ℂ) + T * Complex.I)) =
      g 0 := by
  have hi := mellinInv_mellin_logarithmicTestWeight g he hc hg σ (x := 1) zero_lt_one
  simpa only [mellinInv, Complex.ofReal_one, Complex.one_cpow, one_smul,
    logarithmicTestWeight_one] using hi

/-- For any complex constant and an even smooth compact test, its normalized
weighted Mellin integral equals that constant times g(0). Factor the constant
out of the integral and apply inversion at one. This evaluates conductor terms. -/
theorem normalized_const_mellin_integral (c : ℂ) (g : ℝ → ℂ) (he : ∀ u : ℝ, g (-u) = g u)
    (hc : HasCompactSupport g) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (σ : ℝ) :
    (1 / (2 * Real.pi) : ℝ) •
        (∫ T : ℝ, c * mellin (logarithmicTestWeight g) ((σ : ℂ) + T * Complex.I)) =
      c * g 0 := by
  rw [MeasureTheory.integral_const_mul, ← mul_smul_comm, normalized_mellin_integral g he hc hg σ]

/-- For a natural conductor and an even smooth compact test, the original and
dual conductor terms together contribute log(q)*g(0) on any vertical line.
Each is a constant Mellin integral; the real conductor logarithm is fixed
by conjugation. This gives the conductor term of the explicit formula. -/
theorem normalized_integral_paired_conductor_mellin (q : ℕ) (g : ℝ → ℂ) (he : ∀ u : ℝ, g (-u) = g u)
    (hc : HasCompactSupport g) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (σ : ℝ) :
    (1 / (2 * Real.pi) : ℝ) •
        ((∫ T : ℝ,
            ((Real.log q : ℝ) : ℂ) / 2 *
              mellin (logarithmicTestWeight g) ((σ : ℂ) + T * Complex.I)) +
          (∫ T : ℝ,
            star (((Real.log q : ℝ) : ℂ) / 2) *
              mellin (logarithmicTestWeight g) ((σ : ℂ) + T * Complex.I))) =
      ((Real.log q : ℝ) : ℂ) * g 0 := by
  rw [smul_add, normalized_const_mellin_integral _ g he hc hg σ,
    normalized_const_mellin_integral _ g he hc hg σ]
  simp only [Complex.star_def, map_div₀, Complex.conj_ofReal, map_ofNat]
  ring

end PseudoPrime.AnalyticNumberTheory.General
