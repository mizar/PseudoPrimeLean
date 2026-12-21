/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleDerivative

/-! # Weighted one-sided averages from the signed primitive -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The decreasing multiplier for the primitive. Its exponential
compensates for the change of variable and the critical-line amplitude. -/
@[expose]
noncomputable def triangleMultiplier (b v : ℝ) : ℝ :=
  2 * (1 - v) * Real.exp (-3 * b * v / 2)

/-- Differentiate the primitive multiplier by the product rule. -/
private theorem multiplier_deriv (b v : ℝ) :
    HasDerivAt (triangleMultiplier b) (-(2 + 3 * b * (1 - v)) * Real.exp (-3 * b * v / 2)) v := by
  have h := hasDerivAt_id' v
  convert ((h.const_sub 1).const_mul 2).mul (((h.const_mul (-3 * b)).div_const 2).exp) using 1
  · rfl
  · ring

/-- A nonpositive primitive with initial value -2 gives an upper
bound 4 after integration against the decreasing multiplier. -/
private theorem multiplier_integral {b : ℝ} (hb : |b| ≤ 0.0066) {F D : ℝ → ℝ}
    (hd : ∀ v, HasDerivAt F (D v) v) (hc : Continuous D) (h0 : F 0 = -2)
    (hn : ∀ v ∈ Set.Icc (0 : ℝ) 1, F v ≤ 0) :
    (∫ v in (0 : ℝ)..1, triangleMultiplier b v * D v) ≤ 4 := by
  let w := fun v ↦ -(2 + 3 * b * (1 - v)) * Real.exp (-3 * b * v / 2)
  have hm (v : ℝ) :
    HasDerivAt (fun z ↦ triangleMultiplier b z * F z) (w v * F v + triangleMultiplier b v * D v)
      v :=
    (multiplier_deriv b v).mul (hd v)
  have hw : Continuous (triangleMultiplier b) :=
    continuous_iff_continuousAt.mpr (fun v ↦ (multiplier_deriv b v).continuousAt)
  have he :=
    intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le zero_le_one (g := fun z ↦
      triangleMultiplier b z * F z) (g' := fun z ↦ w z * F z + triangleMultiplier b z * D z)
      (fun v _ ↦ (hm v).continuousAt.continuousWithinAt) (fun v _ ↦ (hm v).hasDerivWithinAt)
      ((hw.mul hc).integrableOn_Icc)
  have hsign (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    triangleMultiplier b v * D v ≤ w v * F v + triangleMultiplier b v * D v := by
    have h := mul_le_mul_of_nonneg_right (abs_le.mp hb).1 (sub_nonneg.mpr hv.2.le)
    have ht : 0 ≤ 2 + 3 * b * (1 - v) := by linarith only [h, hv.1]
    exact
      le_add_of_nonneg_left
        (mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (Real.exp_pos _).le)
          (hn v ⟨hv.1.le, hv.2.le⟩))
  have h := he hsign
  simp only [triangleMultiplier, sub_self, mul_zero, zero_mul, sub_zero, zero_div, Real.exp_zero,
    mul_one, h0] at h
  exact h.trans_eq (by norm_num only)

/-- The derivative of the primitive along the exponential path, with
the Jacobian included. -/
private noncomputable def pathSlope (L b T v : ℝ) : ℝ :=
  (Chebyshev.psi (Real.exp L) + Real.log (2 * Real.pi) - Real.exp (L + b * v) +
      Real.exp ((L + b * v) / 2) * ∑ ρ ∈ zerosUpTo T, triangleInstant ρ (L + b * v)) *
    (Real.exp (L + b * v) * b)

/-- The path derivative is continuous since its zero sum is finite. -/
private theorem slope_continuous (L b T : ℝ) : Continuous (pathSlope L b T) := by
  have hc : Continuous (fun v : ℝ ↦ L + b * v) :=
    continuous_const.add (continuous_const.mul continuous_id')
  have hs : Continuous (fun v ↦ ∑ ρ ∈ zerosUpTo T, triangleInstant ρ (L + b * v)) :=
    continuous_finsetSum _ (fun ρ _ ↦ (triangle_instant_continuous ρ).comp hc)
  exact
    ((continuous_const.sub (Real.continuous_exp.comp hc)).add
          ((Real.continuous_exp.comp (hc.div_const 2)).mul hs)).mul
      ((Real.continuous_exp.comp hc).mul continuous_const)

/-- Apply the chain rule and cancel the logarithm on the path. -/
private theorem slope_deriv (hRH : RiemannHypothesis) (L b : ℝ) {T : ℝ} (hT : 0 ≤ T) (v : ℝ) :
    HasDerivAt (fun u ↦ triangleResidual (Real.exp L) T (Real.exp (L + b * u))) (pathSlope L b T v)
      v := by
  have he := (((hasDerivAt_id' v).const_mul b).const_add L).exp
  have hd := triangle_residual_deriv hRH (Real.exp L) hT (Real.exp_pos (L + b * v))
  rw [Real.log_exp, ← Real.exp_half] at hd
  rw [mul_one] at he
  exact hd.comp v he

/-- A single truncation height works throughout the path. The signed
primitive has value -2 at its initial point in either direction. -/
private theorem slope_integral (hRH : RiemannHypothesis) {L b : ℝ} (hL : 1 ≤ L)
    (hb : |b| ≤ 0.0066) :
    ∀ᶠ T : ℝ in Filter.atTop,
      (∫ v in (0 : ℝ)..1, triangleMultiplier b v * pathSlope L b T v) ≤ 4 := by
  have hx := Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le hL)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ),
    triangle_primitive_le (M := Real.exp (L + 1)) hRH hx] with T hT h
  apply multiplier_integral hb (slope_deriv hRH L b hT) (slope_continuous L b T)
  · simp only [triangleResidual, trianglePrimitive, mul_zero, add_zero, sub_self, zero_mul,
      zero_div, Complex.zero_re, Finset.sum_const_zero, zero_pow (by decide : 2 ≠ 0)]
    ring
  intro v hv
  have hh := mul_le_mul_of_nonneg_right (abs_le.mp hb).1 hv.1
  have hk := mul_le_mul_of_nonneg_right (abs_le.mp hb).2 hv.1
  apply sub_nonpos.mpr
  apply h
  · exact Real.one_lt_exp_iff.mpr (by linarith only [hL, hh, hv.2])
  · exact Real.exp_le_exp.mpr (by linarith only [hk, hv.2])

/-- Exponentially tilted triangular density on the unit interval. -/
@[expose]
noncomputable def triangleDensity (b v : ℝ) : ℝ :=
  2 * (1 - v) * Real.exp (b * v / 2)

/-- Total mass of the tilted triangular density. -/
@[expose]
noncomputable def triangleD (b : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, triangleDensity b v

/-- The tilted density is continuous for all real parameters. -/
theorem triangle_density_cont (b : ℝ) : Continuous (triangleDensity b) := by
  exact
    (continuous_const.mul (continuous_const.sub continuous_id')).mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id').div_const 2))

/-- Multiplication cancels the amplitude and Jacobian of the zero
terms, leaving the untilted density in front of the phase sum. -/
private theorem slope_factor (L b T v : ℝ) :
    triangleMultiplier b v * pathSlope L b T v =
      b * Real.exp L *
        ((Chebyshev.psi (Real.exp L) + Real.log (2 * Real.pi)) * triangleDensity (-b) v -
            Real.exp L * triangleDensity b v +
          Real.exp (L / 2) * (2 * (1 - v) * ∑ ρ ∈ zerosUpTo T, triangleInstant ρ (L + b * v))) := by
  have h1 :
    Real.exp (-3 * b * v / 2) * Real.exp (L + b * v) = Real.exp L * Real.exp (-b * v / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-b * v / 2) * Real.exp (L + b * v) = Real.exp L * Real.exp (b * v / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (-b * v / 2) * Real.exp ((L + b * v) / 2) = Real.exp (L / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold triangleMultiplier pathSlope triangleDensity
  rw [show ∀ a c d e : ℝ, a * c * (d * (e * b)) = b * a * ((c * e) * d) from fun a c d e ↦ by ring,
    h1, mul_assoc (Real.exp L), mul_add, mul_sub (Real.exp (-b * v / 2)), h2, ←
    mul_assoc (Real.exp (-b * v / 2)) (Real.exp ((L + b * v) / 2)), h3]
  ring

/-- Integrate the factorization at a finite height using continuity
of all three terms. -/
private theorem slope_eval (hRH : RiemannHypothesis) (L b : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ v in (0 : ℝ)..1, triangleMultiplier b v * pathSlope L b T v) =
      b * Real.exp L *
        ((Chebyshev.psi (Real.exp L) + Real.log (2 * Real.pi)) * triangleD (-b) -
            Real.exp L * triangleD b +
          Real.exp (L / 2) * ∑ ρ ∈ zerosUpTo T, triangleSigned L b ρ) := by
  have hc : Continuous (fun v : ℝ ↦ L + b * v) :=
    continuous_const.add (continuous_const.mul continuous_id')
  have hs : Continuous (fun v ↦ ∑ ρ ∈ zerosUpTo T, triangleInstant ρ (L + b * v)) :=
    continuous_finsetSum _ (fun ρ _ ↦ (triangle_instant_continuous ρ).comp hc)
  have hw : Continuous (fun v : ℝ ↦ 2 * (1 - v)) :=
    continuous_const.mul (continuous_const.sub continuous_id')
  have h1 :=
    (continuous_const (y := Chebyshev.psi (Real.exp L) + Real.log (2 * Real.pi))).fun_mul
      (triangle_density_cont (-b))
  have h2 := (continuous_const (y := Real.exp L)).fun_mul (triangle_density_cont b)
  have h3 := (continuous_const (y := Real.exp (L / 2))).fun_mul (hw.fun_mul hs)
  simp_rw [slope_factor]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((h1.fun_sub h2).intervalIntegrable _ _)
      (h3.intervalIntegrable _ _),
    intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, triangle_finite_integral hRH hT]
  rfl

/-- Under RH the signed triangular average controls the psi error for
either sign of b. Pass to the limit only after integrating finite sums. -/
theorem triangle_average (hRH : RiemannHypothesis) {L b : ℝ} (hL : 1 ≤ L) (hb : |b| ≤ 0.0066)
    (hs : Summable (triangleZeroWeight |b|)) :
    b * Real.exp L *
        ((Chebyshev.psi (Real.exp L) + Real.log (2 * Real.pi)) * triangleD (-b) -
            Real.exp L * triangleD b +
          Real.exp (L / 2) * ∑' ρ, triangleSigned L b ρ) ≤
      4 := by
  have ht := (triangle_signed_limit hRH L b hs).const_mul (Real.exp (L / 2))
  apply le_of_tendsto ((ht.const_add _).const_mul _)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ), slope_integral hRH hL hb] with T hT h
  exact (slope_eval hRH L b hT).symm.trans_le h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
