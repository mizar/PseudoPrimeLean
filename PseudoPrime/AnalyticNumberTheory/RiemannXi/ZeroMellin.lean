/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.CenteredHadamard

/-!
# Mellin evaluation of the xi zero resolvents

The centered Hadamard series and its derivative identify the residue and origin terms.
Under RH, critical-line separation and summable power mass permit termwise
Mellin inversion and differentiation. The integrated zero sum has normalized
norm at most `2 B/(sqrt x (log x)²)` for `x > 1`, with `B` the Riemann zero mass.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- Under RH, the inverse-square xi mass on the zero subtype equals twice the
Riemann zero mass. Restrict the known all-point identity to actual zeros and
identify the complex norm square. This fixes the constant in integrated zero errors. -/
theorem tsum_zeroInvSq_eq_two_mass_RH (hRH : RiemannHypothesis) :
    (∑' ρ : Zero, (riemannXiZeroMultiplicity (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) =
      2 * riemannZeroMass := by
  have he :
    (∑' ρ : Zero, (riemannXiZeroMultiplicity (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) =
      (∑' ρ : ℂ,
        if riemannXi ρ = 0 then (riemannXiZeroMultiplicity ρ : ℝ) / Complex.normSq ρ else 0) := by
    have ht :=
      tsum_subtype_eq_of_support_subset (s := {ρ : ℂ | riemannXi ρ = 0}) (f := fun ρ : ℂ ↦
        if riemannXi ρ = 0 then (riemannXiZeroMultiplicity ρ : ℝ) / Complex.normSq ρ else 0)
        (by
          intro ρ hρ
          by_contra hn
          change riemannXi ρ ≠ 0 at hn
          exact hρ (by simp only [ite_eq_right hn]))
    rw [← ht]
    apply tsum_congr
    intro ρ
    change _ = if riemannXi (ρ : ℂ) = 0 then _ else 0
    rw [ite_eq_left ρ.property, Complex.normSq_eq_norm_sq]
  rw [he, tsum_multiplicityInvSq_eq_two_mass_RH hRH]

end PseudoPrime.AnalyticNumberTheory.RiemannXi
