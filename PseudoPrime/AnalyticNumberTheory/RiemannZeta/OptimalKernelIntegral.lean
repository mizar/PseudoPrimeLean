/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelBounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Logarithmically weighted derivative budget for the kernel -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Integrable majorant on frequencies above one. The constant A
absorbs the log of the reciprocal window width. -/
@[expose]
noncomputable def kernelTailWeight (A x : ℝ) : ℝ :=
  (A + 10 * Real.log x) * (14 / x ^ 2 + 49 / x ^ 4)

/-- Primitive vanishing at infinity, obtained by integrating each
inverse power with the affine logarithmic weight. -/
private noncomputable def tailPrimitive (A x : ℝ) : ℝ :=
  -14 * ((A + 10 * Real.log x + 10) * x⁻¹) - 49 / 3 * ((A + 10 * Real.log x + 10 / 3) * (x⁻¹) ^ 3)

/-- Differentiation cancels the constant offsets 10 and 10/3.
Only positive arguments occur in the tail integral. -/
private theorem tail_primitive_deriv (A : ℝ) (x : ℝ) (hx : x ∈ Set.Ici (1 : ℝ)) :
    HasDerivAt (tailPrimitive A) (kernelTailWeight A x) x := by
  have hn : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
  have hl := ((Real.hasDerivAt_log hn).const_mul 10).const_add A
  have hi := (hasDerivAt_id' x).inv hn
  convert
    (((hl.add_const 10).mul hi).const_mul (-14)).sub
      (((hl.add_const (10 / 3)).mul (hi.pow 3)).const_mul (49 / 3)) using
    1
  · rfl
  · simp only [kernelTailWeight, Pi.pow_apply, Pi.inv_apply, div_eq_mul_inv, ← inv_pow]
    ring

/-- The log term divided by x tends to zero, as do the two
constant terms. This suffices for both powers in the primitive. -/
private theorem log_weight_limit (A c : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ (A + 10 * Real.log x + c) * x⁻¹) Filter.atTop (nhds 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hc (a : ℝ) : Filter.Tendsto (fun x : ℝ ↦ a / x) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  simpa only [id_eq, div_eq_mul_inv, add_mul, mul_assoc, mul_zero, add_zero] using
    ((hc A).add (h.const_mul 10)).add (hc c)

/-- The second logarithmic contribution has two extra inverse powers
and therefore also vanishes at infinity. -/
private theorem tail_primitive_limit (A : ℝ) :
    Filter.Tendsto (tailPrimitive A) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have ht :=
    ((log_weight_limit A 10).const_mul (-14)).sub
      (((log_weight_limit A (10 / 3)).mul (h.pow 2)).const_mul (49 / 3))
  unfold tailPrimitive
  rw [mul_zero, zero_mul, mul_zero, sub_zero] at ht
  simpa only [mul_assoc, ← pow_succ', show 2 + 1 = (3 : ℕ) by decide] using ht

/-- The majorant is nonnegative above the split point because
the affine logarithmic weight has nonnegative constant term. -/
private theorem tail_weight_nonneg {A : ℝ} (ha : 0 ≤ A) (x : ℝ) (hx : x ∈ Set.Ioi (1 : ℝ)) :
    0 ≤ kernelTailWeight A x := by
  have h := Real.log_nonneg (Set.mem_Ioi.mp hx).le
  exact
    mul_nonneg (add_nonneg ha (mul_nonneg (by norm_num only) h))
      (add_nonneg (div_nonneg (by norm_num only) (sq_nonneg _))
        (div_nonneg (by norm_num only) (pow_nonneg (zero_le_one.trans (Set.mem_Ioi.mp hx).le) 4)))

/-- Integrability of the tail follows from the finite limit of its
primitive and the sign of the derivative. -/
theorem kernel_tail_integrable {A : ℝ} (ha : 0 ≤ A) :
    MeasureTheory.IntegrableOn (kernelTailWeight A) (Set.Ioi 1) := by
  exact
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (tail_primitive_deriv A) (tail_weight_nonneg ha)
      (tail_primitive_limit A)

/-- Integrate the logarithmically weighted tail exactly. The terms
14 and 49/9 in the last summand come from the two log moments. -/
theorem kernel_tail_integral {A : ℝ} (ha : 0 ≤ A) :
    (∫ x in Set.Ioi (1 : ℝ), kernelTailWeight A x) = A * (14 + 49 / 3) + 10 * (14 + 49 / 9) := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (tail_primitive_deriv A)
      (tail_weight_nonneg ha) (tail_primitive_limit A),
    tailPrimitive, Real.log_one, inv_one]
  ring

/-- Absolute error integral on a measurable set, bounded by any
integrable pointwise majorant. This also supplies absolute integrability. -/
private theorem weighted_domination {s : Set ℝ} (hs : MeasurableSet s) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : MeasureTheory.IntegrableOn g s) (h : ∀ x ∈ s, |f x| ≤ g x) :
    MeasureTheory.IntegrableOn f s ∧ (∫ x in s, |f x|) ≤ ∫ x in s, g x := by
  have hi : MeasureTheory.IntegrableOn f s :=
    MeasureTheory.Integrable.mono' hg hf.aestronglyMeasurable
      (MeasureTheory.ae_restrict_of_forall_mem hs fun x hx ↦ by
        rw [Real.norm_eq_abs]
        exact h x hx)
  exact
    ⟨hi, MeasureTheory.integral_mono_ae hi.abs hg (MeasureTheory.ae_restrict_of_forall_mem hs h)⟩

/-- A bounded counting discrepancy on the first unit interval
contributes at most 3 A/2 after integration by parts. -/
theorem kernel_head_error {A : ℝ} (ha : 0 ≤ A) {E : ℝ → ℝ} (he : Measurable E)
    (hb : ∀ x ∈ Set.Ioc (0 : ℝ) 1, |E x| ≤ A) :
    let f := fun x ↦ E x * deriv (fun y ↦ (differenceKernel y - 1) / y) x
    MeasureTheory.IntegrableOn f (Set.Ioc 0 1) ∧
      (∫ x in Set.Ioc (0 : ℝ) 1, |f x|) ≤ A * (3 / 2) := by
  intro f
  have hm : Measurable f := he.mul (measurable_deriv _)
  have h (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) : |f x| ≤ A * (3 / 2) := by
    unfold f
    rw [abs_mul]
    exact mul_le_mul (hb x hx) (kernel_quotient_small hx) (abs_nonneg _) ha
  have hi : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ A * (3 / 2)) (Set.Ioc 0 1) :=
    MeasureTheory.integrableOn_const
  have ht := weighted_domination measurableSet_Ioc hm hi h
  simpa only [MeasureTheory.setIntegral_const, Real.volume_real_Ioc, sub_zero,
    max_eq_left zero_le_one, one_smul] using ht

/-- With logarithmic growth of the counting discrepancy the tail
error is absolutely integrable with explicit integral bound. -/
theorem kernel_tail_error {A : ℝ} (ha : 0 ≤ A) {E : ℝ → ℝ} (he : Measurable E)
    (hb : ∀ x ∈ Set.Ioi (1 : ℝ), |E x| ≤ A + 10 * Real.log x) :
    let f := fun x ↦ E x * deriv (fun y ↦ differenceKernel y / y) x
    MeasureTheory.IntegrableOn f (Set.Ioi 1) ∧
      (∫ x in Set.Ioi (1 : ℝ), |f x|) ≤ A * (14 + 49 / 3) + 10 * (14 + 49 / 9) := by
  intro f
  have hm : Measurable f := he.mul (measurable_deriv _)
  have h (x : ℝ) (hx : x ∈ Set.Ioi (1 : ℝ)) : |f x| ≤ kernelTailWeight A x := by
    unfold f kernelTailWeight
    rw [abs_mul]
    exact
      mul_le_mul (hb x hx) (kernel_quotient_tail (zero_lt_one.trans hx)) (abs_nonneg _)
        ((abs_nonneg _).trans (hb x hx))
  rw [← kernel_tail_integral ha]
  exact weighted_domination measurableSet_Ioi hm (kernel_tail_integrable ha) h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
