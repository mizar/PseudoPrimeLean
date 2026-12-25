/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalMellinDerivative

/-! # The Mellin integral of the nonnegative kernel complement -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The unregularized complement contains only a nonnegative
integrand at positive frequencies. Its tail carries the Mellin pole. -/
@[expose]
noncomputable def kernelComplement (p u : ℝ) : ℝ :=
  u ^ (-p - 1) * (1 - differenceKernel u)

/-- On the open positive axis convert the exponential to a real
power and combine the denominator with the exponent. -/
private theorem mellin_piece_power (c p : ℝ) {u : ℝ} (hu : 0 < u) :
    mellinPiece c p u = u ^ (-p - 1) * (differenceKernel u - c) := by
  rw [mellinPiece, kernelQuotient, Real.rpow_sub_one hu.ne', Real.rpow_def_of_pos hu, mul_neg,
    neg_mul, div_mul_eq_mul_div, mul_div_assoc]

/-- On (0,1] a constant majorizes the complement for p at most one. -/
theorem kernel_complement_head {p : ℝ} (hp : p ≤ 1) :
    MeasureTheory.IntegrableOn (kernelComplement p) (Set.Ioc 0 1) := by
  have hi : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 1) :=
    MeasureTheory.integrableOn_const
  have he : MeasureTheory.IntegrableOn (mellinPiece 1 p) (Set.Ioc 0 1) := by
    apply MeasureTheory.Integrable.mono' hi (mellin_piece_measurable 1 p).aestronglyMeasurable
    exact
      MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
        rw [Real.norm_eq_abs]
        exact mellin_piece_head_le hu hp
  apply he.neg.congr_fun _ measurableSet_Ioc
  intro u hu
  rw [Pi.neg_apply, mellin_piece_power 1 p hu.1, kernelComplement]
  ring

/-- Above one the power alone dominates the kernel factor since
the cosine transform lies between zero and one. -/
private theorem mellin_tail_integrable {p : ℝ} (hp : 0 < p) :
    MeasureTheory.IntegrableOn (mellinPiece 0 p) (Set.Ioi 1) := by
  have hi :=
    integrableOn_Ioi_rpow_of_lt (show -p - 1 < -1 by linarith only [hp]) (zero_lt_one (α := ℝ))
  apply MeasureTheory.Integrable.mono' hi (mellin_piece_measurable 0 p).aestronglyMeasurable
  refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
  have h := zero_lt_one.trans (Set.mem_Ioi.mp hu)
  rw [Real.norm_eq_abs, mellin_piece_power 0 p h, sub_zero,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h.le _) (difference_kernel_nonneg u))]
  exact mul_le_of_le_one_right (Real.rpow_nonneg h.le _) (difference_kernel_le u)

/-- Separate the pole term on the infinite interval. This pointwise
identity is used for both integrability and the integral value. -/
private theorem complement_tail_eq (p : ℝ) :
    Set.EqOn (kernelComplement p) (fun u ↦ u ^ (-p - 1) - mellinPiece 0 p u) (Set.Ioi 1) := by
  intro u hu
  simp only [kernelComplement, mellin_piece_power 0 p (zero_lt_one.trans (Set.mem_Ioi.mp hu)),
    sub_zero, mul_sub, mul_one]

/-- Positive p ensures tail convergence, while p at most one
suffices for the head. Both parts are needed for changing order. -/
theorem kernel_complement_integrable {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    MeasureTheory.IntegrableOn (kernelComplement p) (Set.Ioi 0) := by
  have hi :=
    integrableOn_Ioi_rpow_of_lt (show -p - 1 < -1 by linarith only [hp.1]) (zero_lt_one (α := ℝ))
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact
    (kernel_complement_head hp.2).union
      ((hi.sub (mellin_tail_integrable hp.1)).congr_fun (complement_tail_eq p).symm
        measurableSet_Ioi)

/-- For positive p the Mellin integral of the complement equals
1/p minus the regular part. This is the pole subtraction at one. -/
theorem kernel_complement_integral {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    (∫ u in Set.Ioi (0 : ℝ), kernelComplement p u) = 1 / p - kernelRegular p := by
  have h : Set.EqOn (kernelComplement p) (fun u ↦ -mellinPiece 1 p u) (Set.Ioc 0 1) := by
    intro u hu
    simp only [kernelComplement, mellin_piece_power 1 p hu.1]
    ring
  have ha : -p - 1 < -1 := by linarith only [hp.1]
  have hi := (kernel_complement_integrable hp).mono_set (Set.Ioi_subset_Ioi zero_le_one)
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (kernel_complement_head hp.2) hi,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (complement_tail_eq p),
    MeasureTheory.integral_neg,
    MeasureTheory.integral_sub (integrableOn_Ioi_rpow_of_lt ha zero_lt_one)
      (mellin_tail_integrable hp.1),
    integral_Ioi_rpow_of_lt ha zero_lt_one, Real.one_rpow, sub_add_cancel, neg_div_neg_eq,
    kernelRegular, intervalIntegral.integral_of_le zero_le_one]
  ring

/-- A positive-strip identity for the nonnegative complement
determines both regularized Mellin moments by comparing coefficients. -/
theorem kernel_moments_of_complement
    (h :
      ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        p * (∫ u in Set.Ioi (0 : ℝ), kernelComplement p u) =
          Real.Gamma (1 - p) * Real.cos (Real.pi * p / 2) * differenceAverage (fun x ↦ |x| ^ p)) :
    KernelMoments := by
  apply kernel_moments_of_transform kernel_regular_deriv
  refine Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun p hp ↦ ?_
  rw [← h p hp, kernel_complement_integral ⟨hp.1, hp.2.le⟩, mul_sub, mul_div_cancel₀ _ hp.1.ne']

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
