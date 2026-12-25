/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleDerivative

/-! # A right derivative for the signed Chebyshev primitive -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At every positive argument the right derivative of the integrated
Chebyshev function is ψ. On a sufficiently short right interval the
floor is fixed, so both endpoint bounds give the same affine function. -/
theorem psi_integral_right {y : ℝ} (hy : 0 < y) :
    HasDerivWithinAt Arithmetic.psiIntegralSum (Chebyshev.psi y) (Set.Ici y) y := by
  have hd :=
    (((hasDerivAt_id' y).sub_const y).mul_const (Chebyshev.psi y)).add_const
      (Arithmetic.psiIntegralSum y)
  rw [one_mul] at hd
  apply hd.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Nat.lt_floor_add_one y))] with z hz hu
    have hle := Set.mem_Ici.mp hz
    have hf := Nat.floor_eq_on_Ico ⌊y⌋₊ z ⟨(Nat.floor_le hy.le).trans hle, hu⟩
    have he : Chebyshev.psi z = Chebyshev.psi y := by
      rw [Chebyshev.psi_eq_psi_coe_floor z, hf, ← Chebyshev.psi_eq_psi_coe_floor y]
    have hb := Arithmetic.psi1_bounds hy hle
    rw [he] at hb
    exact sub_eq_iff_eq_add.mp (le_antisymm hb.2 hb.1)
  · rw [sub_self, zero_mul, zero_add]

/-- Continuity from the left follows by squeezing the difference
between zero and the endpoint slope. The right derivative supplies
continuity on the other side, including at prime powers. -/
theorem psi_integral_continuous {y : ℝ} (hy : 0 < y) :
    ContinuousAt Arithmetic.psiIntegralSum y := by
  refine continuousAt_iff_continuous_left_right.mpr ⟨?_, (psi_integral_right hy).continuousWithinAt⟩
  have h := tendsto_const_nhds (x := Arithmetic.psiIntegralSum y) (f := nhdsWithin y (Set.Iic y))
  have hi : Filter.Tendsto (fun z ↦ z) (nhdsWithin y (Set.Iic y)) (nhds y) := nhdsWithin_le_nhds
  have hl := h.sub (((tendsto_const_nhds (x := y)).sub hi).mul_const (Chebyshev.psi y))
  rw [sub_self, zero_mul, sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hy)] with z hz hp
    exact sub_le_comm.mp (Arithmetic.psi1_bounds hp hz).2
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hy)] with z hz hp
    exact
      sub_nonneg.mp
        ((mul_nonneg (sub_nonneg.mpr hz) (Chebyshev.psi_nonneg z)).trans
          (Arithmetic.psi1_bounds hp hz).1)

/-- The primitive of the signed formula is anchored at 2, below
the entire window. Its finite zero sum uses the same cutoff T
as the instantaneous phases in the window estimate. -/
@[expose]
noncomputable def signedPrimitive (T y : ℝ) : ℝ :=
  Arithmetic.psiIntegralSum y - Arithmetic.psiIntegralSum 2 - (y ^ 2 - 2 ^ 2) / 2 +
    Real.log (2 * Real.pi) * (y - 2) +
    ∑ ρ ∈ zerosUpTo T, trianglePrimitive 2 y ρ

/-- The selected-zero formula with an empty intermediate band controls
the signed primitive uniformly up to M once the ordinate tail is small. -/
theorem signed_primitive_bound (hRH : RiemannHypothesis) (M : ℝ) :
    ∀ᶠ T in Filter.atTop, 0 ≤ T ∧ ∀ y : ℝ, 2 < y → y ≤ M → |signedPrimitive T y| ≤ 2 := by
  have ht := (ordinateTail_tendsto_zero hRH).const_mul (M ^ (3 / 2 : ℝ) + (2 : ℝ) ^ (3 / 2 : ℝ))
  rw [mul_zero] at ht
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ), ht.eventually (gt_mem_nhds one_pos)] with T hT
    hs
  refine ⟨hT, fun y hy hm ↦ ?_⟩
  have hb :=
    psi1_selected_signed hRH hT le_rfl one_lt_two hy ∅ (Finset.empty_subset _)
      (fun ρ hρ ↦ False.elim (Finset.notMem_empty ρ hρ))
  simp only [Finset.sum_empty, add_zero, sub_self, mul_zero, zero_add, Complex.re_sum] at hb
  have hn : 0 ≤ ordinateTail T := by
    rw [ordinateTail_eq]
    exact tsum_nonneg (fun ρ ↦ (ordinateTailWeight_bound hRH T ρ).1)
  have he :=
    mul_le_mul_of_nonneg_right
      (add_le_add_left
        (Real.rpow_le_rpow (two_pos.trans hy).le hm (by norm_num only : (0 : ℝ) ≤ 3 / 2))
        ((2 : ℝ) ^ (3 / 2 : ℝ)))
      hn
  apply hb.trans
  linarith only [he, Set.mem_Iio.mp hs]

/-- The smooth part of the primitive has the finite sum of phases
as its oscillatory derivative. Differentiate before passing to any limit. -/
private theorem signed_smooth_deriv (hRH : RiemannHypothesis) {T y : ℝ} (hT : 0 ≤ T) (hy : 0 < y) :
    HasDerivAt
      (fun z ↦
        -(Arithmetic.psiIntegralSum 2) - (z ^ 2 - 2 ^ 2) / 2 + Real.log (2 * Real.pi) * (z - 2) +
          ∑ ρ ∈ zerosUpTo T, trianglePrimitive 2 z ρ)
      (-y + Real.log (2 * Real.pi) +
        Real.sqrt y * ∑ ρ ∈ zerosUpTo T, triangleInstant ρ (Real.log y))
      y := by
  have hd :=
    HasDerivAt.fun_sum (u := zerosUpTo T) (A := fun ρ z ↦ trianglePrimitive 2 z ρ) (A' := fun ρ ↦
      Real.sqrt y * triangleInstant ρ (Real.log y))
      (fun ρ hρ ↦
        triangle_primitive_deriv hRH ((mem_zerosUpTo hT).mp hρ).1 ((mem_zerosUpTo hT).mp hρ).2.1 2
          hy)
  rw [← Finset.mul_sum] at hd
  have h := hasDerivAt_id' y
  convert
    (((hasDerivAt_const y (-Arithmetic.psiIntegralSum 2)).sub
              (((h.pow 2).sub_const (2 ^ 2)).div_const 2)).add
          ((h.sub_const 2).const_mul (Real.log (2 * Real.pi)))).add
      hd using
    1
  ring

/-- The primitive is continuous at every positive endpoint, including
the jumps of ψ, by continuity of the integrated term and the smooth part. -/
theorem signed_primitive_continuous (hRH : RiemannHypothesis) {T y : ℝ} (hT : 0 ≤ T) (hy : 0 < y) :
    ContinuousAt (signedPrimitive T) y := by
  have h := (psi_integral_continuous hy).add (signed_smooth_deriv hRH hT hy).continuousAt
  convert h using 1
  ext z
  simp only [signedPrimitive, Pi.add_apply, sub_eq_add_neg, ← add_assoc]

/-- The right derivative includes the value of ψ at the endpoint.
Adding the smooth derivative supplies the signed finite explicit formula. -/
theorem signed_primitive_right (hRH : RiemannHypothesis) {T y : ℝ} (hT : 0 ≤ T) (hy : 0 < y) :
    HasDerivWithinAt (signedPrimitive T)
      (Chebyshev.psi y - y + Real.log (2 * Real.pi) +
        Real.sqrt y * ∑ ρ ∈ zerosUpTo T, triangleInstant ρ (Real.log y))
      (Set.Ici y) y := by
  have h := (psi_integral_right hy).add (signed_smooth_deriv hRH hT hy).hasDerivWithinAt
  convert h using 1
  · ext z
    simp only [signedPrimitive, Pi.add_apply, sub_eq_add_neg, ← add_assoc]
  · ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
