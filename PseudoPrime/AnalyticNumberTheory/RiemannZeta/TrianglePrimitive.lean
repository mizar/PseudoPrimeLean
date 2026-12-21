/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleMode
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SelectedZeroIntegral
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OrdinateTailLimitRH

/-! # Uniform signed primitive bounds for the triangular average -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The ordinate tail tends to zero by the summable xi majorant.
This allows a single height cutoff throughout a compact window. -/
theorem ordinateTail_tendsto_zero (hRH : RiemannHypothesis) :
    Filter.Tendsto ordinateTail Filter.atTop (nhds 0) := by
  have hp (ρ : ℂ) :
    Filter.Tendsto (fun T ↦ ordinateTailWeight T ρ) Filter.atTop (nhds (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop |ρ.im|] with T hT
    simp only [ordinateTailWeight_eq, not_lt.mpr hT, and_false, ↓reduceIte]
  have hb :
    ∀ᶠ T : ℝ in Filter.atTop,
      ∀ ρ : ℂ, ‖ordinateTailWeight T ρ‖ ≤ 2 * RiemannXi.inversePowerZeroWeight 2 ρ := by
    filter_upwards with T ρ
    rw [Real.norm_eq_abs, abs_of_nonneg (ordinateTailWeight_bound hRH T ρ).1]
    exact (ordinateTailWeight_bound hRH T ρ).2
  have hs := (RiemannXi.summable_inversePowerZeroWeight (by norm_num only : (1 : ℝ) < 2)).mul_left 2
  simpa only [tsum_zero, ← ordinateTail_eq] using tendsto_tsum_of_dominated_convergence hs hp hb

/-- Finite height truncations of the signed series converge to the full
sum by absolute domination, for either orientation of the average. -/
theorem triangle_signed_limit (hRH : RiemannHypothesis) (L b : ℝ)
    (hs : Summable (triangleZeroWeight |b|)) :
    Filter.Tendsto (fun T ↦ ∑ ρ ∈ zerosUpTo T, triangleSigned L b ρ) Filter.atTop
      (nhds (∑' ρ, triangleSigned L b ρ)) := by
  classical
  let f := fun (T : ℝ) (ρ : ℂ) ↦ if ρ ∈ zerosUpTo T then triangleSigned L b ρ else 0
  have hp (ρ : ℂ) : Filter.Tendsto (fun T ↦ f T ρ) Filter.atTop (nhds (triangleSigned L b ρ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop |ρ.im|] with T hT
    by_cases h : riemannZeta ρ = 0 ∧ 0 ≤ ρ.re
    · exact (ite_eq_left ((mem_zerosUpTo ((abs_nonneg _).trans hT)).mpr ⟨h.1, h.2, hT⟩)).symm
    · simp only [f, triangleSigned, h, ↓reduceIte, ite_self]
  have hb : ∀ᶠ T : ℝ in Filter.atTop, ∀ ρ : ℂ, ‖f T ρ‖ ≤ triangleZeroWeight |b| ρ := by
    filter_upwards with T ρ
    have h := triangle_signed_norm hRH L b ρ
    unfold f
    split
    · exact h
    · rw [norm_zero]
      exact (norm_nonneg _).trans h
  apply (tendsto_tsum_of_dominated_convergence hs hp hb).congr'
  filter_upwards with T
  rw [tsum_eq_sum (s := zerosUpTo T) (fun ρ hρ ↦ by simp only [f, hρ, ↓reduceIte])]
  exact Finset.sum_congr rfl (fun ρ hρ ↦ ite_eq_left hρ)

/-- A single zero's real contribution to the primitive difference
between x and y, including multiplicity. -/
@[expose]
noncomputable def trianglePrimitive (x y : ℝ) (ρ : ℂ) : ℝ :=
  ((riemannZetaZeroMultiplicity ρ : ℂ) *
      (((y : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1)))).re

/-- A signed integrated explicit formula with a sharp height cutoff.
Use the selected-zero estimate with an empty intermediate band. -/
private theorem primitive_forward (hRH : RiemannHypothesis) {x y T : ℝ} (hx : 1 < x) (hy : x < y)
    (hT : 0 ≤ T) :
    |Arithmetic.psiIntegralSum y - Arithmetic.psiIntegralSum x - (y ^ 2 - x ^ 2) / 2 +
          Real.log (2 * Real.pi) * (y - x) +
          ∑ ρ ∈ zerosUpTo T, trianglePrimitive x y ρ| ≤
      (y ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ)) * ordinateTail T + 1 := by
  have h :=
    psi1_selected_signed hRH hT le_rfl hx hy ∅ (Finset.empty_subset _)
      (fun ρ hρ ↦ False.elim (Finset.notMem_empty ρ hρ))
  simpa only [trianglePrimitive, Finset.sum_empty, add_zero, sub_self, sub_zero, mul_zero, zero_add,
    Complex.re_sum] using h

/-- Interchanging endpoints just negates the signed primitive error.
The same cutoff therefore works in both orientations. -/
private theorem primitive_both (hRH : RiemannHypothesis) {x y T : ℝ} (hx : 1 < x) (hy : 1 < y)
    (hT : 0 ≤ T) :
    |Arithmetic.psiIntegralSum y - Arithmetic.psiIntegralSum x - (y ^ 2 - x ^ 2) / 2 +
          Real.log (2 * Real.pi) * (y - x) +
          ∑ ρ ∈ zerosUpTo T, trianglePrimitive x y ρ| ≤
      (y ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ)) * ordinateTail T + 1 := by
  have ht : 0 ≤ ordinateTail T := by
    rw [ordinateTail_eq]
    exact tsum_nonneg (fun ρ ↦ (ordinateTailWeight_bound hRH T ρ).1)
  rcases lt_trichotomy x y with h | h | h
  · exact primitive_forward hRH hx h hT
  · subst y
    simp only [trianglePrimitive, sub_self, zero_div, mul_zero, Complex.zero_re,
      Finset.sum_const_zero, add_zero, abs_zero]
    have hp := Real.rpow_nonneg (zero_lt_one.trans hx).le (3 / 2 : ℝ)
    exact add_nonneg (mul_nonneg (add_nonneg hp hp) ht) one_pos.le
  · have he (ρ : ℂ) : trianglePrimitive x y ρ = -trianglePrimitive y x ρ := by
      rw [trianglePrimitive, trianglePrimitive, ← neg_sub (↑x ^ (ρ + 1) : ℂ), neg_div, mul_neg,
        Complex.neg_re]
    simp_rw [he, Finset.sum_neg_distrib]
    rw [add_comm (y ^ (3 / 2 : ℝ)), ← abs_neg]
    convert primitive_forward hRH hy h hT using 2
    ring

/-- For any fixed upper endpoint M, all sufficiently large truncations
bound the one-sided psi error simultaneously for 1 < y ≤ M. Multiplying
by y - x chooses the correct side without dividing by a small interval. -/
theorem triangle_primitive_le (hRH : RiemannHypothesis) {x M : ℝ} (hx : 1 < x) :
    ∀ᶠ T : ℝ in Filter.atTop,
      ∀ y : ℝ,
        1 < y →
          y ≤ M →
          (y - x) * (Chebyshev.psi x - x + Real.log (2 * Real.pi)) +
              (∑ ρ ∈ zerosUpTo T, trianglePrimitive x y ρ) ≤
            (y - x) ^ 2 / 2 + 2 := by
  have ht := (ordinateTail_tendsto_zero hRH).const_mul (M ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ))
  rw [mul_zero] at ht
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ), ht.eventually (gt_mem_nhds one_pos)] with T hT
    hsmall y hy hyM
  have hn : 0 ≤ ordinateTail T := by
    rw [ordinateTail_eq]
    exact tsum_nonneg (fun ρ ↦ (ordinateTailWeight_bound hRH T ρ).1)
  have he :=
    mul_le_mul_of_nonneg_right
      (add_le_add_left
        (Real.rpow_le_rpow (zero_lt_one.trans hy).le hyM (by norm_num only : (0 : ℝ) ≤ 3 / 2))
        (x ^ (3 / 2 : ℝ)))
      hn
  have hmono :
    (y - x) * Chebyshev.psi x ≤ Arithmetic.psiIntegralSum y - Arithmetic.psiIntegralSum x := by
    rcases le_total x y with h | h
    · exact (Arithmetic.psi1_bounds (zero_lt_one.trans hx) h).1
    · linarith only [(Arithmetic.psi1_bounds (zero_lt_one.trans hy) h).2]
  have h := (abs_le.mp (primitive_both hRH hx hy hT)).2
  linarith only [hmono, h, he, hsmall]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
