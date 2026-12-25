/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalMellinExpansion

/-! # The Gamma and cosine factors in the negative Mellin strip -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A quartic bound for the error in a quadratic approximation
suffices to determine its right-hand Mellin coefficients. -/
private theorem quadratic_squeeze {f : ℝ → ℝ} {c k : ℝ}
    (h : ∀ x : ℝ, 0 < x → f x ∈ Set.Icc (1 + c * x ^ 2) (1 + c * x ^ 2 + k * x ^ 4)) :
    MellinExpansion f 1 0 c := by
  let r := fun x : ℝ ↦ (f x - 1) / x ^ 2
  have ht : Filter.Tendsto (fun x : ℝ ↦ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := nhdsWithin_le_nhds
  have hu : Filter.Tendsto (fun x : ℝ ↦ c + k * x ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
    have hl := ((ht.pow 2).const_mul k).const_add c
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hl
    exact hl
  have he : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), c ≤ r x ∧ r x ≤ c + k * x ^ 2 := by
    refine Filter.Eventually.mono self_mem_nhdsWithin fun x hx ↦ ?_
    have hp := Set.mem_Ioi.mp hx
    unfold r
    rw [le_div_iff₀ (sq_pos_of_pos hp), div_le_iff₀ (sq_pos_of_pos hp)]
    exact ⟨by linarith only [(h x hp).1], by linarith only [(h x hp).2]⟩
  refine
    ⟨r,
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu (he.mono fun _ hx ↦ hx.1)
        (he.mono fun _ hx ↦ hx.2),
      ?_⟩
  refine Filter.Eventually.mono self_mem_nhdsWithin fun x hx ↦ ?_
  rw [zero_mul, add_zero]
  unfold r
  rw [div_mul_cancel₀ _ (sq_pos_of_pos (Set.mem_Ioi.mp hx)).ne', add_sub_cancel]

/-- The normalized sine in Euler's reflection formula has quadratic
coefficient -π²/6 by the cubic and quintic bounds for sine. -/
private theorem mellin_sine :
    MellinExpansion (fun x ↦ Real.sin (Real.pi * x) / (Real.pi * x)) 1 0 (-(Real.pi ^ 2) / 6) := by
  apply quadratic_squeeze (k := Real.pi ^ 4 / 120)
  intro x hx
  have hp := mul_pos Real.pi_pos hx
  rw [Set.mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp]
  exact
    ⟨by linarith only [Real.sin_ge_sub_cube hp.le], by
      linarith only [Real.sin_le_sub_cube_add_pow_five hp.le]⟩

/-- The cosine in the Mellin factor has quadratic coefficient -π²/8. -/
theorem mellin_cosine :
    MellinExpansion (fun x ↦ Real.cos (Real.pi * x / 2)) 1 0 (-(Real.pi ^ 2) / 8) := by
  apply quadratic_squeeze (k := Real.pi ^ 4 / 384)
  intro x _
  exact
    ⟨by linarith only [Real.one_sub_sq_div_two_le_cos (x := Real.pi * x / 2)], by
      linarith only [Real.cos_le_one_sub_sq_div_two_add_pow_four (Real.pi * x / 2)]⟩

/-- The normalized sine cancels the reflected product on the open
unit interval, where all real denominators are nonzero. -/
private theorem gamma_reflection_unit {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.Gamma (1 + x) * Real.Gamma (1 - x) * (Real.sin (Real.pi * x) / (Real.pi * x)) = 1 := by
  have hp := mul_pos Real.pi_pos hx.1
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (mul_lt_of_lt_one_right Real.pi_pos hx.2)
  rw [add_comm, Real.Gamma_add_one hx.1.ne', mul_assoc x, Real.Gamma_mul_Gamma_one_sub, ←
    mul_div_assoc, mul_assoc x, div_mul_cancel₀ _ hs.ne', mul_comm x, div_self hp.ne']

/-- The linear Gamma term is Euler's constant for the argument 1-x.
Determine the quadratic term from reflection and coefficient uniqueness. -/
theorem mellin_gamma_minus :
    MellinExpansion (fun x ↦ Real.Gamma (1 - x)) 1 Real.eulerMascheroniConstant
      (Real.eulerMascheroniConstant ^ 2 / 2 + Real.pi ^ 2 / 12) := by
  obtain ⟨c, h⟩ := mellin_analytic gamma_analytic_one Real.hasDerivAt_Gamma_one
  rw [Real.Gamma_one] at h
  have he := (mellin_reflected h).mul mellin_sine
  have hu :=
    he.congr (g := fun _ ↦ (1 : ℝ))
      (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦ gamma_reflection_unit hx)
  have h₀ : MellinExpansion (fun _ ↦ (1 : ℝ)) 1 0 0 := by
    simpa only [zero_mul, add_zero] using mellin_linear 1 0
  rw [one_mul] at hu
  have hc : c = Real.eulerMascheroniConstant ^ 2 / 2 + Real.pi ^ 2 / 12 := by
    linarith only [(hu.unique h₀).2]
  simpa only [hc, neg_one_mul, mul_neg, neg_neg, mul_one, neg_sq, one_pow, sub_eq_add_neg] using
    h (-1)

/-- The second-order factor multiplying the absolute distance moment
in the negative Mellin strip. The net trigonometric term is -π²/24. -/
theorem mellin_gamma_cos :
    MellinExpansion (fun x ↦ Real.Gamma (1 - x) * Real.cos (Real.pi * x / 2)) 1
      Real.eulerMascheroniConstant (Real.eulerMascheroniConstant ^ 2 / 2 - Real.pi ^ 2 / 24) := by
  have h := mellin_gamma_minus.mul mellin_cosine
  simp only [one_mul, mul_one, mul_zero, add_zero, zero_add] at h
  convert h using 1
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
