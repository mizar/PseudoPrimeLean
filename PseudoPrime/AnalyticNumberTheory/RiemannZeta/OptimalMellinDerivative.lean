/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalDistanceMoment

/-! # Differentiation of the regularized Mellin transform -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The kernel quotient and the exponential factor are measurable
at every real exponent, including the assigned value at zero. -/
theorem mellin_piece_measurable (c p : ℝ) : Measurable (mellinPiece c p) := by
  have h : Measurable (kernelQuotient c) :=
    (difference_kernel_differentiable.continuous.measurable.sub measurable_const).div measurable_id
  exact (Real.measurable_exp.comp (Real.measurable_log.neg.mul_const p)).mul h

/-- Below one and for p less than one the exponential is at most
the reciprocal frequency. The gap bound cancels the singularity. -/
theorem mellin_piece_head_le {u p : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) (hp : p ≤ 1) :
    |mellinPiece 1 p u| ≤ 1 := by
  have he : Real.exp (-Real.log u * p) ≤ u⁻¹ := by
    have h := mul_le_of_le_one_right (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2)) hp
    exact (Real.exp_le_exp.mpr h).trans_eq (by rw [Real.exp_neg, Real.exp_log hu.1])
  have hq : |kernelQuotient 1 u| ≤ u := by
    rw [kernelQuotient, abs_div, abs_of_pos hu.1, div_le_iff₀ hu.1]
    linarith only [kernel_gap_small (Set.Ioc_subset_Icc_self hu), sq_nonneg u]
  rw [mellinPiece, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul he hq (abs_nonneg _) (inv_pos.mpr hu.1).le).trans_eq (inv_mul_cancel₀ hu.1.ne')

/-- Above one and for p greater than minus one the exponential
loses at most one inverse power. The remaining tail is quadratic. -/
theorem mellin_piece_tail_le {u p : ℝ} (hu : u ∈ Set.Ioi (1 : ℝ)) (hp : -1 ≤ p) :
    |mellinPiece 0 p u| ≤ 49 / u ^ 2 := by
  have hx := zero_lt_one.trans (Set.mem_Ioi.mp hu)
  have he : Real.exp (-Real.log u * p) ≤ u := by
    have h := mul_le_mul_of_nonneg_left hp (Real.log_nonneg (Set.mem_Ioi.mp hu).le)
    exact
      (Real.exp_le_exp.mpr (show -Real.log u * p ≤ Real.log u by linarith only [h])).trans_eq
        (Real.exp_log hx)
  rw [mellinPiece, kernelQuotient, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (div_nonneg (difference_kernel_nonneg _) hx.le)]
  refine (mul_le_mul_of_nonneg_right he (div_nonneg (difference_kernel_nonneg u) hx.le)).trans ?_
  rw [mul_div_cancel₀ _ hx.ne']
  exact difference_kernel_tail hx

/-- Pointwise differentiation inserts minus the logarithm. Since
the frequency is fixed, no positivity hypothesis is needed here. -/
private theorem mellin_piece_deriv (c u p : ℝ) :
    HasDerivAt (fun t ↦ mellinPiece c t u) (-(Real.log u * mellinPiece c p u)) p := by
  have h := ((hasDerivAt_id' p).const_mul (-Real.log u)).exp.mul_const (kernelQuotient c u)
  apply h.congr_deriv
  rw [mellinPiece]
  ring

/-- Differentiate either part at zero under a local integrable
majorant. Only the zeroth moment is assumed integrable at the center. -/
private theorem mellin_integral_deriv {c : ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hi : MeasureTheory.IntegrableOn (kernelQuotient c) s) {g : ℝ → ℝ}
    (hg : MeasureTheory.IntegrableOn g s)
    (hb : ∀ u ∈ s, ∀ p ∈ Set.Ioo (-1 : ℝ) 1, |Real.log u| * |mellinPiece c p u| ≤ g u) :
    HasDerivAt (fun p ↦ ∫ u in s, mellinPiece c p u) (-(∫ u in s, Real.log u * kernelQuotient c u))
      0 := by
  have he : mellinPiece c 0 = kernelQuotient c := by
    funext u
    simp only [mellinPiece, mul_zero, Real.exp_zero, one_mul]
  have h :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := mellinPiece c) (F' := fun p u ↦
      -(Real.log u * mellinPiece c p u)) (μ := MeasureTheory.volume.restrict s) (bound := g)
      (Ioo_mem_nhds (neg_one_lt_zero (R := ℝ)) zero_lt_one)
      (Filter.Eventually.of_forall fun p ↦ (mellin_piece_measurable c p).aestronglyMeasurable)
      (by
        rw [he]; exact hi)
      ((Real.measurable_log.mul (mellin_piece_measurable c 0)).neg.aestronglyMeasurable)
      (MeasureTheory.ae_restrict_of_forall_mem hs fun u hu p hp ↦ by
        rw [Real.norm_eq_abs, abs_neg, abs_mul]
        exact hb u hu p hp)
      hg (Filter.Eventually.of_forall fun u p _ ↦ mellin_piece_deriv c u p)
  simpa only [he, MeasureTheory.integral_neg] using h.2

/-- The tail derivative is dominated by the already integrated
logarithmic count majorant with zero constant term. -/
private theorem mellin_tail_majorant (u : ℝ) (hu : u ∈ Set.Ioi (1 : ℝ)) (p : ℝ)
    (hp : p ∈ Set.Ioo (-1 : ℝ) 1) : |Real.log u| * |mellinPiece 0 p u| ≤ kernelTailWeight 0 u := by
  have hl := Real.log_nonneg (Set.mem_Ioi.mp hu).le
  rw [abs_of_nonneg hl, kernelTailWeight, zero_add, mul_comm (10 : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl
  refine (mellin_piece_tail_le hu hp.1.le).trans ?_
  have h₁ := inv_nonneg.mpr (sq_nonneg u)
  have h₂ := inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (Set.mem_Ioi.mp hu).le) 4)
  simp only [div_eq_mul_inv]
  linarith only [h₁, h₂]

/-- The derivative at zero is minus the log-weighted coefficient.
On the first interval the dominating function is the absolute logarithm. -/
theorem kernel_regular_deriv : HasDerivAt kernelRegular (-kernelSlope) 0 := by
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp kernel_coeff_head.1
  have h₂ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one (α := ℝ))).mp
      intervalIntegral.intervalIntegrable_log'.abs
  have ha :=
    mellin_integral_deriv measurableSet_Ioc h₁ h₂
      (fun u hu p hp ↦ mul_le_of_le_one_right (abs_nonneg _) (mellin_piece_head_le hu hp.2.le))
  have hb :=
    mellin_integral_deriv measurableSet_Ioi kernel_coeff_tail.1 (kernel_tail_integrable le_rfl)
      mellin_tail_majorant
  unfold kernelRegular kernelSlope
  simp only [intervalIntegral.integral_of_le zero_le_one, neg_add]
  exact ha.add hb

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
