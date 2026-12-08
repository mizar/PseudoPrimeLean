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

/-- Three ordinates with adjacent gaps at least one and analytic orders at most D
have energy at most (169/70)D times the order-weighted coefficient mass. -/
theorem three_zero_energy_of_gaps (F : ℂ → ℂ) (ρ : Fin 3 → ℂ) (a : Fin 3 → ℂ) (D : ℕ)
    (hg : ∀ k : Fin 2, 1 ≤ (ρ k.succ).im - (ρ k.castSucc).im)
    (hm : ∀ i, analyticOrderNatAt F (ρ i) ≤ D) :
    Analysis.ExponentialMeanSquare.energy
        (Analysis.ExponentialMeanSquare.exponentialSum Finset.univ (fun i ↦ (ρ i).im)
          (fun i ↦ (analyticOrderNatAt F (ρ i) : ℂ) * a i)) ≤
      (169 / 70 * (D : ℝ)) * ∑ i, (analyticOrderNatAt F (ρ i) : ℝ) * ‖a i‖ ^ 2 := by
  apply (Analysis.ExponentialMeanSquare.energy_three_of_unit_gaps _ _ hg).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, Complex.norm_natCast, mul_pow, sq, ← mul_assoc (D : ℝ)]
  exact
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm i)) (Nat.cast_nonneg _)) (sq_nonneg _)

/-- An auxiliary row budget controls the difference of two actual zero-height
prefixes, with the original analytic multiplicities in the resulting bound. -/
theorem finite_zero_block_point_le_aux {F : ℂ → ℂ} (S : Finset ℂ) (a : ℂ → ℂ) (h : ℂ → ℝ)
    {U T R : ℝ} (hU : 0 ≤ U) (hUT : U ≤ T) (hR₀ : 0 ≤ R) (hh : ∀ ρ ∈ S, 0 < h ρ)
    (hR :
      ∀ ρ ∈ S,
        (∑ z ∈ S,
            (analyticOrderNatAt F z : ℝ) * h z *
              PseudoPrime.Analysis.ExponentialMeanSquare.gramKernel (ρ.im - z.im)) ≤
          R * h ρ) :
    ‖PseudoPrime.Analysis.ExponentialMeanSquare.exponentialSum S Complex.im
              (PseudoPrime.Analysis.ExponentialMeanSquare.heightCoefficients Complex.im
                (fun ρ ↦ ((analyticOrderNatAt F ρ : ℝ) : ℂ) * a ρ) T)
              0 -
            PseudoPrime.Analysis.ExponentialMeanSquare.exponentialSum S Complex.im
              (PseudoPrime.Analysis.ExponentialMeanSquare.heightCoefficients Complex.im
                (fun ρ ↦ ((analyticOrderNatAt F ρ : ℝ) : ℂ) * a ρ) U)
              0‖ ^
        2 ≤
      4 * (1 + 2 * T - U) * (R * ∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℝ) * ‖a ρ‖ ^ 2) :=
  PseudoPrime.Analysis.ExponentialMeanSquare.block_point_le_aux_rows S Complex.im
    (fun ρ ↦ (analyticOrderNatAt F ρ : ℝ)) h a hU hUT hR₀ (fun _ _ ↦ Nat.cast_nonneg _) hh hR

end PseudoPrime.AnalyticNumberTheory.General
