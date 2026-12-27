/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleSecondVariation
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ExponentialLogWeightedSummation

/-! # Refined principal sum and logarithmic Mangoldt error -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem refined_density_mul_integrable {f : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y)
    (hyb : y ≤ Real.exp (21 / 8 : ℝ)) (hf : ContinuousOn f (Set.Icc 0 y)) :
    IntervalIntegrable (fun u : ℝ ↦ f u * refinedSecondDensity u) MeasureTheory.volume 0 y := by
  have hQ := refined_second_integrable.mono_set (Set.Ioc_subset_Ioc le_rfl hyb)
  have hprod :=
    MeasureTheory.IntegrableOn.mul_continuousOn_of_subset hQ hf measurableSet_Ioc isCompact_Icc
      (Set.Ioc_subset_Icc_self : Set.Ioc (0 : ℝ) y ⊆ _)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
  simpa only [mul_comm] using hprod

/-- Split the actual logarithmic Mangoldt integral into its linear main term
and genuine arithmetic error. Continuity times the integrable density justifies
subtraction and the scale factor. This preserves the exact normalization in both sums. -/
theorem refined_log_integral_split {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hyb : y ≤ Real.exp (21 / 8 : ℝ)) :
    (∫ u : ℝ in (0 : ℝ)..y,
        AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (x * u) * refinedSecondDensity u) =
      x * (∫ u : ℝ in (0 : ℝ)..y, u * refinedSecondDensity u) +
        ∫ u : ℝ in (0 : ℝ)..y,
          (AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (x * u) - x * u) *
            refinedSecondDensity u := by
  have hiM :=
    refined_density_mul_integrable hy hyb
      (AnalyticNumberTheory.Arithmetic.continuousOn_logWeightedMangoldtSum_scaled hx y)
  have hiL :=
    refined_density_mul_integrable (f := fun u : ℝ ↦ x * u) hy hyb
      (continuous_const.mul continuous_id).continuousOn
  have h := intervalIntegral.integral_sub hiM hiL
  have he :
    (fun u : ℝ ↦
        AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (x * u) * refinedSecondDensity u -
          (x * u) * refinedSecondDensity u) =
      (fun u : ℝ ↦
        (AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (x * u) - x * u) *
          refinedSecondDensity u) := by
    funext u
    ring
  rw [he] at h
  simp only [mul_assoc, intervalIntegral.integral_const_mul] at h
  linarith only [h]

/-- The finite-cutoff main coefficient reconstructed from the second Abel density and
both endpoint terms. Multiplication by the square root of the scale gives the main term. -/
noncomputable def refinedPrincipalMain (y : ℝ) : ℝ :=
  (∫ u : ℝ in (0 : ℝ)..y, u * refinedSecondDensity u) - y ^ 2 * refinedWeightDeriv y +
    y * refinedWeight y

/-- At positive scale and a cutoff within support, the principal sum minus its main term
is exactly the logarithmic Mangoldt error integral and both endpoint errors, normalized by
the square root of the scale. Split the double Abel integral and rearrange the terms. -/
theorem refined_principal_error_identity {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hyb : y ≤ Real.exp (21 / 8 : ℝ)) :
    (∑ n ∈ Finset.Ioc 0 ⌊x * y⌋₊,
          (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) x n).re) -
        Real.sqrt x * refinedPrincipalMain y =
      ((∫ u : ℝ in (0 : ℝ)..y,
              (AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (x * u) - x * u) *
                refinedSecondDensity u) -
            y * refinedWeightDeriv y *
              (AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (x * y) - x * y) +
          refinedWeight y * (Chebyshev.psi (x * y) - x * y)) /
        Real.sqrt x := by
  rw [refined_principal_double_abel hx hy hyb, refined_log_integral_split hx hy hyb]
  dsimp only [refinedPrincipalMain]
  have hs := (Real.sqrt_pos.mpr hx).ne'
  rw [sub_eq_iff_eq_add, div_eq_iff hs, add_mul, div_mul_cancel₀ _ hs, mul_right_comm (Real.sqrt x),
    ← sq, Real.sq_sqrt hx.le]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
