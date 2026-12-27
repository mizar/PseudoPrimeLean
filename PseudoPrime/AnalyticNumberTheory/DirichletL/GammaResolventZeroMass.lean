/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.RationalResolventApproximation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import PseudoPrime.AnalyticNumberTheory.DirichletL.PoissonZeroSum

/-! # The signed Gamma resolvent against completed L-function zeros

The centered Poisson estimates retain the signed conductor coefficient and give
an absolute error less than 24. Kernel-checked domination transfers the bound to Gamma mass.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-- Under individual RH for a primitive nonprincipal character with nonprincipal inverse,
a divisor-weighted real resolvent term equals its real Poisson term. A nonzero divisor
forces real part one half; a zero divisor makes both sides vanish. This connects the
ordinate-only kernel to the completed Hadamard identity. -/
theorem completed_resolventTerm_eq_poisson {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hRH : GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1)
    (a : ℝ) (ρ : ℂ) :
    (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) * (a / (a ^ 2 + ρ.im ^ 2)) =
      (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
        (a / Complex.normSq ((((1 / 2 : ℝ) + a) : ℂ) - ρ)) := by
  by_cases hD : MeromorphicOn.divisor χ.completedLFunction Set.univ ρ = 0
  · simp only [hD, Int.cast_zero, zero_mul]
  · have hr :=
      completed_zero_re_eq_half_of_RH hRH hp hinv (completed_zero_of_divisor_ne_zero hne hD)
    have hn : Complex.normSq ((((1 / 2 : ℝ) + a) : ℂ) - ρ) = a ^ 2 + ρ.im ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.sub_im, Complex.add_im, Complex.ofReal_im, hr]
      ring
    rw [hn]

/-- Under individual RH, the divisor-weighted resolvent series is summable for positive scale.
Identify each term with a summable Poisson term to the right of one half.
This justifies rearranging signed finite combinations of resolvent series. -/
theorem summable_completed_resolvent_terms {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hRH : GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {a : ℝ} (ha : 0 < a) :
    Summable
      (fun ρ : ℂ ↦
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
          (a / (a ^ 2 + ρ.im ^ 2))) := by
  have hs : 1 / 2 < ((((1 / 2 : ℝ) + a) : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith only [ha]
  have hpS := (hasSum_completed_poisson hq hRH hp hne hinv hs).summable
  have hn : 1 / 2 + a - 1 / 2 = a := by ring
  simp only [Complex.add_re, Complex.ofReal_re, hn] at hpS
  exact hpS.congr (fun ρ ↦ (completed_resolventTerm_eq_poisson hRH hp hne hinv a ρ).symm)

end PseudoPrime.AnalyticNumberTheory.DirichletL
