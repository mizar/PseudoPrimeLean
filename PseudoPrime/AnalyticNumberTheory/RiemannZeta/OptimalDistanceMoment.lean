/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPowerCell
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelMoments

/-! # Mellin coefficients of the histogram distance moment -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A finite sum of expansions is obtained by summing the coefficients.
No interchange with an infinite series is required. -/
theorem mellin_finset_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (a b c : ι → ℝ)
    (h : ∀ i, MellinExpansion (f i) (a i) (b i) (c i)) :
    MellinExpansion (fun p ↦ ∑ i ∈ s, f i p) (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  classical
    induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, zero_mul, add_zero] using mellin_linear 0 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/-- The normalized pair average acts linearly on second-order
expansions. Apply the finite sum rule to the two indices in turn. -/
private theorem mellin_bin_mean {f : ℕ → ℕ → ℝ → ℝ} {a b c : ℕ → ℕ → ℝ}
    (h : ∀ i j, MellinExpansion (f i j) (a i j) (b i j) (c i j)) :
    MellinExpansion (fun p ↦ binMean (fun i j ↦ f i j p)) (binMean a) (binMean b) (binMean c) := by
  let s := Finset.range 48
  have he :=
    mellin_finset_sum s _ _ _ _ fun i ↦
      mellin_finset_sum s _ _ _ _ fun j ↦ (h i j).scale ((binMass i : ℝ) * binMass j)
  simpa only [s, binMean, div_eq_mul_inv, mul_comm _ ((10 : ℝ) ^ 10)⁻¹] using
    he.scale ((10 : ℝ) ^ 10)⁻¹

/-- The distance moment has coefficients given by the negative log
mean and half the second log moment. The unit constant follows from
the exact normalization of both histograms. -/
theorem difference_power_expansion :
    MellinExpansion (fun p ↦ differenceAverage (fun x ↦ |x| ^ p)) 1
      (-differenceAverage (fun x ↦ -Real.log x))
      (differenceAverage (fun x ↦ Real.log x ^ 2) / 2) := by
  have h :=
    mellin_bin_mean (f := fun i j p ↦ pairCell i j (fun x ↦ |x| ^ p)) (a := fun _ _ ↦ 1) (b :=
      fun i j ↦ -pairCell i j (fun x ↦ -Real.log x)) (c := fun i j ↦
      pairCell i j (fun x ↦ Real.log x ^ 2) / 2) pair_cell_expansion
  rw [bin_mean_const, bin_mean_div] at h
  simpa only [pairCell, differenceAverage, binMean, mul_neg, Finset.sum_neg_distrib, neg_div] using
    h

/-- The scalar Gamma factor and the absolute distance moment together
give the expected Mellin coefficients of the normalized complement. -/
theorem distance_gamma_expansion :
    MellinExpansion
      (fun p ↦
        Real.Gamma (1 - p) * Real.cos (Real.pi * p / 2) * differenceAverage (fun x ↦ |x| ^ p))
      1 (-densityShift) ((densityShift ^ 2 + densityVariance) / 2) := by
  have h := mellin_gamma_cos.mul difference_power_expansion
  rw [density_shift_integral, density_variance_integral]
  convert h using 1 <;> ring

/-- Regularized Mellin integrand at argument -p. The exponential
form makes differentiation in p valid for every positive frequency. -/
@[expose]
noncomputable def mellinPiece (c p u : ℝ) : ℝ :=
  Real.exp (-Real.log u * p) * kernelQuotient c u

/-- Split the transform into a bounded-frequency correction and the
tail. The pole has been removed by subtracting one below frequency one. -/
@[expose]
noncomputable def kernelRegular (p : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..1, mellinPiece 1 p u) + ∫ u in Set.Ioi (1 : ℝ), mellinPiece 0 p u

/-- At zero both exponential factors are one, so the regularized
transform is the constant moment. -/
theorem kernel_regular_zero : kernelRegular 0 = kernelConstant := by
  simp only [kernelRegular, mellinPiece, mul_zero, Real.exp_zero, one_mul, kernelConstant]

/-- Differentiating the regular part once supplies the two nonconstant
coefficients of one minus p times that regular part. -/
theorem kernel_regular_expansion (hd : HasDerivAt kernelRegular (-kernelSlope) 0) :
    MellinExpansion (fun p ↦ 1 - p * kernelRegular p) 1 (-kernelConstant) kernelSlope := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE (a := (0 : ℝ)))
  have hn := ht.neg
  rw [neg_neg] at hn
  refine ⟨_, hn, Filter.Eventually.mono self_mem_nhdsWithin fun p hp ↦ ?_⟩
  simp only [slope_def_field, sub_zero, kernel_regular_zero]
  have he := div_mul_cancel₀ (kernelRegular p - kernelConstant) (Set.mem_Ioi.mp hp).ne'
  linear_combination p * he

/-- Compare the two expansions of the same normalized transform.
Only the transform identity near zero and the first derivative of
the regular part are required, not a second differentiation under the integral. -/
theorem kernel_moments_of_transform (hd : HasDerivAt kernelRegular (-kernelSlope) 0)
    (he :
      ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        1 - p * kernelRegular p =
          Real.Gamma (1 - p) * Real.cos (Real.pi * p / 2) * differenceAverage (fun x ↦ |x| ^ p)) :
    KernelMoments := by
  have h := ((kernel_regular_expansion hd).congr he).unique distance_gamma_expansion
  exact ⟨neg_injective h.1, by linarith only [h.2]⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
