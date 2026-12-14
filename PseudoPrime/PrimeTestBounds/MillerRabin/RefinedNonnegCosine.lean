/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCellDeriv
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope

/-! # Cosine integration on the nonnegative side of the Appendix A remainder -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The first derivative on the reflected exponential interval. -/
noncomputable def refinedTailRefSlope (S x : ℝ) : ℝ :=
  (-refinedAppendixJump / 2) * Real.exp ((x - S) / 2)

/-- The second derivative on the reflected exponential interval. -/
noncomputable def refinedTailRefCurvature (S x : ℝ) : ℝ :=
  (-refinedAppendixJump / 4) * Real.exp ((x - S) / 2)

/-- The exponential models supply the derivative and curvature needed
for integration by parts before the first convolution cell. -/
theorem refined_tail_ref_models (S : ℝ) :
    Continuous (refinedTailRefSlope S) ∧
      Continuous (refinedTailRefCurvature S) ∧
      (∀ x, HasDerivAt (refinedTailRefSlope S) (refinedTailRefCurvature S x) x) ∧
      (∀ x < refinedPosNode S 0,
        HasDerivAt (fun y ↦ refinedAppendixRemainder (S - y)) (refinedTailRefSlope S x) x) := by
  refine ⟨?_, ?_, hasDerivAt_refined_reflected_expSlope S, ?_⟩
  · change Continuous (fun x ↦ refinedTailRefSlope S x)
    simp only [refinedTailRefSlope]
    fun_prop
  · change Continuous (fun x ↦ refinedTailRefCurvature S x)
    simp only [refinedTailRefCurvature]
    fun_prop
  · intro x hx
    apply hasDerivAt_refined_reflected_exp
    rw [refined_pos_node_zero] at hx
    exact lt_sub_comm.mp hx

/-- There is no slope jump where the exponential interval meets the
first reflected convolution cell. -/
theorem refined_tail_ref_slope_join (S : ℝ) :
    refinedTailRefSlope S (refinedPosNode S 0) =
      refinedPosRefSlope S 578559 (refinedPosNode S 0) := by
  have h := refined_pos_grid_coord S (refinedPosNode S 0) (k := 0) (by decide)
  simp only [Nat.sub_zero, sub_self, mul_zero, sub_zero] at h
  rw [refinedPosRefSlope, h, refined_positive_slope_support]
  rfl

/-- The short interval at zero lies in the next reflected cell because
the translation is smaller than the grid spacing. This controls both the slope
and the Bernstein curvature on that interval. -/
theorem refined_origin_pos_coord (S : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (S - 155 / 10 ^ 8) S) :
    refinedPosRefCoord S 66559 x ∈ Set.Ioo (0 : ℝ) 1 := by
  apply refined_pos_coord_mem S (k := 512000) (by decide)
  rw [refined_pos_grid_next S 512000, refined_pos_node_origin]
  exact ⟨hx.1, by linarith only [hx.2]⟩

/-- The positive piece of the cell straddling zero uses the convolution
and exponential slope model. -/
theorem hasDerivAt_refined_origin_pos_model (S : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (S - 155 / 10 ^ 8) S) :
    HasDerivAt (fun y ↦ refinedAppendixRemainder (S - y)) (refinedPosRefSlope S 66559 x) x := by
  have ht := refined_origin_pos_coord S hx
  exact hasDerivAt_refined_pos_ref_model (by decide) (sub_pos.mpr hx.2) ht.1 ht.2

/-- The cosine identity on [0,S] includes the exponential tail, the
full positive grid and the positive part of the origin cell. Only its
external slope terms remain. -/
theorem refined_nonneg_cosine_parts {S : ℝ} (hS : 50 + 155 / 10 ^ 8 ≤ S) (t : ℝ)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    let a := refinedPosNode S
    let f (x : ℝ) := refinedAppendixRemainder (S - x)
    let q (k : ℕ) := refinedPosRefCurvature S (578559 - k)
    t ^ 2 * (∫ x in (0 : ℝ)..S, f x * Real.cos (x * t)) =
      t * f S * Real.sin (S * t) + refinedPosRefSlope S 66559 S * Real.cos (S * t) -
        refinedTailRefSlope S 0 -
        (∫ x in (0 : ℝ)..a 0, refinedTailRefCurvature S x * Real.cos (x * t)) -
        (∑ k ∈ Finset.range 512000, ∫ x in a k..a (k + 1), q k x * Real.cos (x * t)) -
        ∫ x in a 512000..S, refinedPosRefCurvature S 66559 x * Real.cos (x * t) := by
  let a := refinedPosNode S
  let f (x : ℝ) := refinedAppendixRemainder (S - x)
  have hf : Continuous f :=
    (continuous_refined_appendix_remainder hcontrols).comp' (continuous_const.sub continuous_id')
  have ha : 0 ≤ a 0 := by
    dsimp only [a]
    rw [refined_pos_node_zero]
    exact sub_nonneg.mpr hS
  have he : a 512000 = S - 155 / 10 ^ 8 := refined_pos_node_origin S
  have hb : a 512000 ≤ S := by
    rw [he]
    exact sub_le_self _ (by norm_num only)
  obtain ⟨hs, hq, hd, hdf⟩ := refined_tail_ref_models S
  have hT :=
    AnalyticNumberTheory.General.cosine_integral_twice (a := 0) (b := a 0) (t := t) (f := f) (d :=
      refinedTailRefSlope S) (q := refinedTailRefCurvature S) hf.continuousOn hs.continuousOn
      (fun x hx ↦
        hdf x
          (by
            rw [max_eq_right ha] at hx; exact hx.2))
      (fun x _ ↦ hd x) (hq.intervalIntegrable _ _)
  have hC := refined_pos_cosine_parts S t hcontrols
  obtain ⟨hs', hq'⟩ := refined_pos_ref_continuous S 66559
  have hO :=
    AnalyticNumberTheory.General.cosine_integral_twice (a := a 512000) (b := S) (t := t) (f := f)
      (d := refinedPosRefSlope S 66559) (q := refinedPosRefCurvature S 66559) hf.continuousOn
      hs'.continuousOn
      (fun x hx ↦
        hasDerivAt_refined_origin_pos_model S (by rwa [min_eq_left hb, max_eq_right hb, he] at hx))
      (fun x _ ↦ hasDerivAt_refined_pos_ref_slope S 66559 x) (hq'.intervalIntegrable _ _)
  have hc : Continuous (fun x ↦ f x * Real.cos (x * t)) :=
    hf.mul (Real.continuous_cos.comp' (continuous_id'.mul_const t))
  have hij :=
    intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hc.intervalIntegrable 0 (a 0)) (hc.intervalIntegrable (a 0) (a 512000))
  have hjs :=
    intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hc.intervalIntegrable 0 (a 512000)) (hc.intervalIntegrable (a 512000) S)
  change t ^ 2 * (∫ x in (0 : ℝ)..S, f x * Real.cos (x * t)) = _
  rw [← hjs, ← hij, mul_add, mul_add, hT]
  dsimp only at hC
  rw [hC, hO]
  dsimp only [a, f]
  have hj := refined_pos_grid_slope_join S (k := 511999) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at hj
  simp only [zero_mul, Real.sin_zero, Real.cos_zero, mul_zero, sub_zero, mul_one,
    refined_tail_ref_slope_join, Nat.reduceSub, hj]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
