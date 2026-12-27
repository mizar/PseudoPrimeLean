/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.BacklundEulerLog
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountConjugation
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.BacklundPhaseNumerics

/-! # Backlund zero-count inputs -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The good-height zero-count identity in terms of an Euler-normalized
horizontal zeta argument and a real error function `E`. It states the
Riemann–von Mangoldt normalization needed to connect the Backlund phase bound
to the closed-height count; it does not assert this identity. -/
def EulerPhaseCountIdentity (E : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    2 * Real.pi * Real.exp 1 ≤ t →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 ≤ ρ.re → ρ.im ≠ t) →
      ∀ φ : ℝ → ℝ,
        ContinuousOn φ (Set.Icc (-(1 / 2)) (3 / 2)) →
          (∀ x : ℝ,
            x ∈ Set.Icc (-(1 / 2)) (3 / 2) →
              riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I) =
                (‖riemannZeta ((x : ℂ) + (t : ℂ) * Complex.I)‖ : ℂ) *
                  Complex.exp ((φ x : ℂ) * Complex.I)) →
          φ (3 / 2) =
            (AnalyticNumberTheory.RiemannZeta.backlundZetaLog
                (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).im →
          AnalyticNumberTheory.RiemannZeta.positiveZeroCount t -
              (t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8) =
            φ (1 / 2) / Real.pi + E t

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
