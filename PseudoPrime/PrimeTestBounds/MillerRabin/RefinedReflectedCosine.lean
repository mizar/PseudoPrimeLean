/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNonnegCosine
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellDeriv
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope

/-! # Cosine integration over the full reflected Appendix A support -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The negative piece of the same cell uses the clipped slope model. -/
theorem hasDerivAt_refined_origin_neg_model (S : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo S (S - refinedNegNode 66559 0)) :
    HasDerivAt (fun y ↦ refinedAppendixRemainder (S - y)) (refinedNegRefSlope S 66559 0 x) x := by
  have hleft : S - (refinedNegNode 66559 0 + refinedNegWidth 66559) ≤ S :=
    sub_le_self S refined_neg_origin_mem.2
  exact
    hasDerivAt_refined_neg_full_model (by decide) (refined_divisions_pos 66559) S (sub_neg.mpr hx.1)
      ⟨hleft.trans_lt hx.1, hx.2⟩

/-- Reflection sends the left support endpoint to the right end of the
cosine integral. Evaluate the first node and collect the translation. -/
theorem refined_neg_support_end (S : ℝ) : S - refinedNegNode 0 0 = S + 13 / 2 - 155 / 10 ^ 8 := by
  rw [refined_neg_node_zero]
  ring

private theorem left_support_zero (hc : Continuous refinedAppendixRemainder) :
    refinedAppendixRemainder (155 / 10 ^ 8 - 13 / 2) = 0 := by
  let e : ℝ := 155 / 10 ^ 8 - 13 / 2
  have hz : IsClosed {x : ℝ | refinedAppendixRemainder x = 0} := isClosed_eq hc continuous_const
  have h : Set.Iio e ⊆ {x : ℝ | refinedAppendixRemainder x = 0} := fun _ hx ↦
    refined_appendix_remainder_zero_left hx
  have hcl := closure_minimal h hz
  rw [closure_Iio] at hcl
  exact hcl (Set.mem_Iic.mpr le_rfl)

/-- The twice-integrated cosine identity on the full reflected support.
It contains the two external slopes, the origin jump, the negative grid
jumps, and the curvature integrals. -/
theorem refined_reflected_cosine_parts {S : ℝ} (hS : 50 + 155 / 10 ^ 8 ≤ S) (t : ℝ)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    let a (k : ℕ) := S - refinedNegNode (66559 - k) 0
    let b := refinedPosNode S
    let f (x : ℝ) := refinedAppendixRemainder (S - x)
    let L (k : ℕ) :=
      refinedNegRefSlope S (66558 - k) (refinedAppendixDivisions (66558 - k) - 1) (a k)
    let R (k : ℕ) := refinedNegRefSlope S (66558 - k) 0 (a (k + 1))
    t ^ 2 * (∫ x in (0 : ℝ)..a 66559, f x * Real.cos (x * t)) =
      R 66558 * Real.cos (a 66559 * t) - refinedTailRefSlope S 0 +
          (refinedPosRefSlope S 66559 S - refinedNegRefSlope S 66559 0 S) * Real.cos (S * t) +
          (refinedNegRefSlope S 66559 0 (a 0) - L 0) * Real.cos (a 0 * t) +
          (∑ k ∈ Finset.range 66558, (R k - L (k + 1)) * Real.cos (a (k + 1) * t)) +
          (∑ k ∈ Finset.range 66559, refinedNegParentError S t (66558 - k)) -
        (∫ x in (0 : ℝ)..b 0, refinedTailRefCurvature S x * Real.cos (x * t)) -
        (∑ k ∈ Finset.range 512000,
          ∫ x in b k..b (k + 1), refinedPosRefCurvature S (578559 - k) x * Real.cos (x * t)) -
        (∫ x in b 512000..S, refinedPosRefCurvature S 66559 x * Real.cos (x * t)) -
        ∫ x in S..a 0, refinedNegRefCurvature S 66559 0 x * Real.cos (x * t) := by
  let a (k : ℕ) := S - refinedNegNode (66559 - k) 0
  let f (x : ℝ) := refinedAppendixRemainder (S - x)
  have hf : Continuous f :=
    (continuous_refined_appendix_remainder hcontrols).comp' (continuous_const.sub continuous_id')
  have ha : S ≤ a 0 := le_sub_iff_add_le.mpr (add_le_of_nonpos_right refined_neg_origin_mem.1)
  obtain ⟨hs, hq, hd⟩ := refined_neg_ref_models S 66559 0
  have hO :=
    AnalyticNumberTheory.General.cosine_integral_twice (a := S) (b := a 0) (t := t) (f := f) (d :=
      refinedNegRefSlope S 66559 0) (q := refinedNegRefCurvature S 66559 0) hf.continuousOn
      hs.continuousOn
      (fun x hx ↦
        hasDerivAt_refined_origin_neg_model S (by rwa [min_eq_left ha, max_eq_right ha] at hx))
      (fun x _ ↦ hd x) (hq.intervalIntegrable _ _)
  have hP := refined_nonneg_cosine_parts hS t hcontrols
  have hN := refined_neg_grid_cosine_parts S t (continuous_refined_appendix_remainder hcontrols)
  have hc : Continuous (fun x ↦ f x * Real.cos (x * t)) :=
    hf.mul (Real.continuous_cos.comp' (continuous_id'.mul_const t))
  have hi :=
    intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hc.intervalIntegrable 0 S) (hc.intervalIntegrable S (a 0))
  have hj :=
    intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hc.intervalIntegrable 0 (a 0)) (hc.intervalIntegrable (a 0) (a 66559))
  have hz : refinedAppendixRemainder (S - a 66559) = 0 := by
    have h : S - a 66559 = 155 / 10 ^ 8 - 13 / 2 := by
      change S - (S - refinedNegNode 0 0) = _
      rw [sub_sub_cancel, refined_neg_node_zero]
    rw [h, left_support_zero (continuous_refined_appendix_remainder hcontrols)]
  change t ^ 2 * (∫ x in (0 : ℝ)..a 66559, f x * Real.cos (x * t)) = _
  rw [← hj, ← hi, mul_add, mul_add, hO]
  dsimp only at hP hN
  rw [hP, hN]
  dsimp only [a, f] at hz ⊢
  rw [hz, zero_mul]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
