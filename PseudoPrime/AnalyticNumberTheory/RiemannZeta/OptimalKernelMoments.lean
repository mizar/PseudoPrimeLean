/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalWindowPhase

/-! # The two Mellin coefficients of the regularized kernel -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The two pieces of the regularized Mellin transform at zero.
The cutoff c is one below unit frequency and zero above it. -/
@[expose]
noncomputable def kernelQuotient (c u : ℝ) : ℝ :=
  (differenceKernel u - c) / u

/-- The constant term after removal of the pole at zero.
The integral on the first interval uses the quadratic gap. -/
@[expose]
noncomputable def kernelConstant : ℝ :=
  (∫ u in (0 : ℝ)..1, kernelQuotient 1 u) + ∫ u in Set.Ioi (1 : ℝ), kernelQuotient 0 u

/-- The coefficient of the linear term at zero, represented by
the two logarithmically weighted integrals of the regularized kernel. -/
@[expose]
noncomputable def kernelSlope : ℝ :=
  (∫ u in (0 : ℝ)..1, Real.log u * kernelQuotient 1 u) +
    ∫ u in Set.Ioi (1 : ℝ), Real.log u * kernelQuotient 0 u

/-- Recover the unweighted quotient by subtracting two affine
logarithmic weights. This transfers absolute integrability. -/
private theorem kernel_quotient_eq (c u : ℝ) :
    kernelQuotient c u = Real.pi * (kernelLogWeight 1 c u - kernelLogWeight 0 c u) := by
  rw [kernelLogWeight, kernelLogWeight, zero_add, ← sub_mul, ← sub_div, add_sub_cancel_right, ←
    mul_assoc, mul_div_cancel₀ _ Real.pi_ne_zero, one_mul, kernelQuotient]

/-- Recover the linear coefficient integrand by removing the
normalization 1/π from the zero-shift logarithmic weight. -/
private theorem kernel_slope_eq (c u : ℝ) :
    Real.log u * kernelQuotient c u = Real.pi * kernelLogWeight 0 c u := by
  rw [kernelLogWeight, zero_add, ← mul_assoc, mul_div_cancel₀ _ Real.pi_ne_zero, kernelQuotient]

/-- Both coefficient integrands are absolutely integrable up to the
origin by the corresponding property of the two shifted weights. -/
theorem kernel_coeff_head :
    IntervalIntegrable (kernelQuotient 1) MeasureTheory.volume 0 1 ∧
      IntervalIntegrable (fun u ↦ Real.log u * kernelQuotient 1 u) MeasureTheory.volume 0 1 := by
  constructor
  · rw [funext (kernel_quotient_eq 1)]
    exact ((kernel_log_head_integrable 1).sub (kernel_log_head_integrable 0)).const_mul _
  · simp only [kernel_slope_eq]
    exact (kernel_log_head_integrable 0).const_mul _

/-- Both coefficient integrands are absolutely integrable above
one by the decay of the shifted weights. -/
theorem kernel_coeff_tail :
    MeasureTheory.IntegrableOn (kernelQuotient 0) (Set.Ioi 1) ∧
      MeasureTheory.IntegrableOn (fun u ↦ Real.log u * kernelQuotient 0 u) (Set.Ioi 1) := by
  constructor
  · rw [funext (kernel_quotient_eq 0)]
    exact ((kernel_log_tail_integrable 1).sub (kernel_log_tail_integrable 0)).const_mul _
  · simp only [kernel_slope_eq]
    exact (kernel_log_tail_integrable 0).const_mul _

/-- The entire family of logarithmic corrections is affine in B.
Absolute integrability justifies separating both pieces at the cutoff. -/
theorem kernel_correction_eq (B : ℝ) :
    kernelCorrection B = (B * kernelConstant + kernelSlope) / Real.pi := by
  have h (c u : ℝ) :
    kernelLogWeight B c u =
      (B * kernelQuotient c u + Real.log u * kernelQuotient c u) / Real.pi := by
    rw [kernelLogWeight, kernelQuotient, div_mul_eq_mul_div, add_mul]
  obtain ⟨ha, hb⟩ := kernel_coeff_head
  obtain ⟨hc, hd⟩ := kernel_coeff_tail
  simp only [kernelCorrection, h, intervalIntegral.integral_div, MeasureTheory.integral_div,
    intervalIntegral.integral_add (ha.const_mul B) hb,
    MeasureTheory.integral_add (hc.const_mul B) hd, intervalIntegral.integral_const_mul,
    MeasureTheory.integral_const_mul, kernelConstant, kernelSlope]
  ring

/-- The two required Mellin evaluations, expressed through the
certified shift and variance of the histogram difference law. -/
@[expose]
def KernelMoments : Prop :=
  kernelConstant = densityShift ∧ 2 * kernelSlope = densityShift ^ 2 + densityVariance

/-- Once the two Mellin identities hold, complete the square to
identify the corrected anchor with the spectral main term. -/
theorem kernel_main_eq (hm : KernelMoments) (L K : ℝ) :
    let B := L / 2 - Real.log L + Real.log K
    B ^ 2 / (2 * Real.pi) + kernelCorrection B = spectralMain L K := by
  intro B
  rw [kernel_correction_eq, hm.1,
    show kernelSlope = (densityShift ^ 2 + densityVariance) / 2 by linarith only [hm.2],
    spectralMain]
  unfold B
  ring

/-- For every finite height the signed zero average lies below the
main term minus the selected phase saving and the anchor improvement. -/
theorem window_phase_bound (hRH : RiemannHypothesis) (hm : KernelMoments) {x K R σ : ℝ} (hx : 0 < x)
    (hl : 43 ≤ Real.log x) (hk : K ∈ Set.Icc (0.38 : ℝ) 0.4) (hr : 0 ≤ R) (hs : σ = 1 ∨ σ = -1)
    {s : Finset ℂ} (hsub : s ⊆ zerosUpTo R) :
    let H := Real.log x / (2 * Real.pi * K) / Real.sqrt x
    densityAverage (fun r ↦ -σ * ∑ ρ ∈ zerosUpTo R, triangleInstant ρ (Real.log x + σ * H * r)) ≤
      spectralMain (Real.log x) K - 0.0307 - ∑ ρ ∈ s, windowSaving (Real.log x) H σ ρ := by
  intro H
  have hh := (kernel_scale_range hx hl hk).1.1
  refine (window_selected_le hRH hh hs hr (Real.log x) hsub).trans (sub_le_sub ?_ le_rfl)
  exact
    (kernel_zero_window hRH hx hl hk hr).trans_eq
      (congrArg (fun z ↦ z - 0.0307) (kernel_main_eq hm (Real.log x) K))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
