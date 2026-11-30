/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.AuxiliarySchurBounds
public import PseudoPrime.AnalyticNumberTheory.General.ZeroMeanSquareBounds

/-! # Auxiliary row weights for finite zero energies -/

public section

namespace PseudoPrime.AnalyticNumberTheory.General

/-- An auxiliary positive row weight gives a finite zero-energy bound
whenever the scaled Gram rows satisfy the supplied cap. The coefficient
energy still counts zeros by their analytic orders. -/
theorem finite_zero_energy_le_aux {F : ℂ → ℂ} (S : Finset ℂ) (a : ℂ → ℂ) (h : ℂ → ℝ) {R : ℝ}
    (hh : ∀ ρ ∈ S, 0 < h ρ)
    (hR :
      ∀ ρ ∈ S,
        (∑ σ ∈ S,
              (analyticOrderNatAt F σ : ℝ) *
                Analysis.ExponentialMeanSquare.gramKernel (ρ.im - σ.im) *
                h σ) /
            h ρ ≤
          R) :
    Analysis.ExponentialMeanSquare.energy
        (Analysis.ExponentialMeanSquare.exponentialSum S Complex.im
          (fun ρ ↦ ((analyticOrderNatAt F ρ : ℝ) : ℂ) * a ρ)) ≤
      R * ∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ) * ‖a ρ‖ ^ 2 :=
  Analysis.ExponentialMeanSquare.energy_le_of_aux_rows S Complex.im
    (fun ρ ↦ (analyticOrderNatAt F ρ : ℝ)) h a (fun _ _ ↦ Nat.cast_nonneg _) hh hR

end PseudoPrime.AnalyticNumberTheory.General
