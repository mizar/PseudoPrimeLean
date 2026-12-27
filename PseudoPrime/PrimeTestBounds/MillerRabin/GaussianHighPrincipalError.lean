/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianLogZetaRemainder
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianPrincipalCentered
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spectral decomposition of the centered Gaussian principal error -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The centered Abel functional pairs the discrepancy with the differentiated weight
on each side of one and includes the shared boundary term. -/
@[expose]
public noncomputable def principalErrorFunctional (Q g : ℝ → ℝ) (edge X y : ℝ) : ℝ :=
  3 * (∫ u in (0 : ℝ)..1, g (X * u) * Q u) - (∫ u in (1 : ℝ)..y, g (X * u) * Q u) - 4 * edge * g X

/-- Linearity of the centered functional applies when all weighted summands are integrable.
A vanishing constant contribution removes the constant from the error split. -/
private theorem principal_error_split_aux {Q E Z G : ℝ → ℝ} {edge X y C : ℝ}
    (hE : ∀ x, E x = Z x + G x - C)
    (hcancel : 3 * (∫ u in (0 : ℝ)..1, Q u) - (∫ u in (1 : ℝ)..y, Q u) - 4 * edge = 0)
    (hQ₁ : IntervalIntegrable Q MeasureTheory.volume 0 1)
    (hQ₂ : IntervalIntegrable Q MeasureTheory.volume 1 y)
    (hZ₁ : IntervalIntegrable (fun u ↦ Z (X * u) * Q u) MeasureTheory.volume 0 1)
    (hZ₂ : IntervalIntegrable (fun u ↦ Z (X * u) * Q u) MeasureTheory.volume 1 y)
    (hG₁ : IntervalIntegrable (fun u ↦ G (X * u) * Q u) MeasureTheory.volume 0 1)
    (hG₂ : IntervalIntegrable (fun u ↦ G (X * u) * Q u) MeasureTheory.volume 1 y) :
    principalErrorFunctional Q E edge X y =
      principalErrorFunctional Q Z edge X y + principalErrorFunctional Q G edge X y := by
  unfold principalErrorFunctional
  simp only [hE, sub_mul, add_mul]
  rw [intervalIntegral.integral_sub (hZ₁.add hG₁) (hQ₁.const_mul C),
    intervalIntegral.integral_sub (hZ₂.add hG₂) (hQ₂.const_mul C),
    intervalIntegral.integral_add hZ₁ hG₁, intervalIntegral.integral_add hZ₂ hG₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linear_combination -C * hcancel

/-- For a reflected power-log profile vanishing to second order at zero, the
centered principal error separates into the zero sum and the decaying remainder. -/
public theorem reflected_principal_error_split (B : Polynomial ℝ) (hRH : RiemannHypothesis)
    {d b X : ℝ} (hd : 0 < d) (hb : 0 < b) (hX : 0 < X) (hB : B.eval 0 = 0)
    (hB' : B.derivative.eval 0 = 0) :
    let W := fun u : ℝ ↦ u ^ d * B.eval (b - Real.log u)
    let F := fun u : ℝ ↦ u * deriv W u
    principalErrorFunctional (deriv F) gaussianLogZetaError (F 1) X (Real.exp b) =
      principalErrorFunctional (deriv F) gaussianLogZetaZeroSum (F 1) X (Real.exp b) +
        principalErrorFunctional (deriv F) gaussianLogZetaRemainder (F 1) X (Real.exp b) := by
  intro W F
  have hle := Real.one_le_exp hb.le
  have hQ := reflected_principal_integrable B hd hb
  have hZ := gaussian_log_zero_scaled_continuous hRH hX (Real.exp b)
  have hG := gaussian_log_remainder_continuous hRH hX (Real.exp b)
  have h₁ : Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc 0 (Real.exp b) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl hle
  have h₂ : Set.uIcc (1 : ℝ) (Real.exp b) ⊆ Set.Icc 0 (Real.exp b) := by
    rw [Set.uIcc_of_le hle]
    exact Set.Icc_subset_Icc zero_le_one le_rfl
  exact
    principal_error_split_aux gaussian_log_error_split (reflected_principal_cancel B hd hb hB hB')
      hQ.1 hQ.2 (hQ.1.continuousOn_mul (hZ.mono h₁)) (hQ.2.continuousOn_mul (hZ.mono h₂))
      (hQ.1.continuousOn_mul (hG.mono h₁)) (hQ.2.continuousOn_mul (hG.mono h₂))

/-- Above the reciprocal cutoff, the remainder is dominated by an inverse-square moment. -/
public theorem principal_rem_high {Q : ℝ → ℝ} {X a b : ℝ} (hX : 0 < X) (ha : 0 < a) (hab : a ≤ b)
    (hcut : 1 ≤ X * a) (hQ : IntervalIntegrable Q MeasureTheory.volume a b) :
    |∫ u in a..b, gaussianLogZetaRemainder (X * u) * Q u| ≤
      (5 / 12 : ℝ) * X⁻¹ ^ 2 * ∫ u in a..b, u⁻¹ ^ 2 * |Q u| := by
  have hi : ContinuousOn (fun u : ℝ ↦ u⁻¹ ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    have hId : ContinuousOn (fun u : ℝ ↦ u) (Set.Icc a b) := continuousOn_id
    exact (hId.inv₀ (fun _ hu ↦ (ha.trans_le hu.1).ne')).pow 2
  rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
  refine
    intervalIntegral.norm_integral_le_of_norm_le hab ?_ ((hQ.abs.continuousOn_mul hi).const_mul _)
  filter_upwards with u hu
  rw [Real.norm_eq_abs, abs_mul]
  refine
    (mul_le_mul_of_nonneg_right
          (gaussian_log_remainder_large (hcut.trans (mul_le_mul_of_nonneg_left hu.1.le hX.le)))
          (abs_nonneg _)).trans_eq
      ?_
  rw [mul_inv, mul_pow]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
