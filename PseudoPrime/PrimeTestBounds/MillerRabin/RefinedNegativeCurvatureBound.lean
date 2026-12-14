/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedReflectedCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellDeriv
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison

/-! # Absolute curvature bounds for the negative Appendix A subcells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- On a negative clipped subcell, a function given by the reflected
kernel has the scaled Bernstein curvature as its second derivative. -/
theorem hasDerivAt_clip_cell_deriv {f : ℝ → ℝ} {fine : Finset ℕ} {j k n : ℕ} (hj : j < 578560)
    (hn : n = if j ∈ fine then 128 else 1) (hk : k < n) {e S x : ℝ}
    (heq : ∀ y, S - y < 0 → f y = refinedSplineClipKernel fine e (S - y)) (hu : S - x < 0)
    (hl : (k : ℝ) / n < 10240 * (S - x - e + 13 / 2) - j)
    (hr : 10240 * (S - x - e + 13 / 2) - j < ((k : ℝ) + 1) / n) :
    HasDerivAt (deriv f)
      (refinedClipCurvature j (k / (n : ℝ)) ((k + 1 : ℝ) / n)
          ((n : ℝ) * (10240 * (S - x - e + 13 / 2) - j) - k) *
        (10240 * (n : ℝ)) ^ 2)
      x := by
  let z (y : ℝ) := 10240 * (S - y - e + 13 / 2) - j
  have hc : Continuous z := by
    dsimp only [z]; fun_prop
  have hs : Continuous (fun y : ℝ ↦ S - y) := continuous_const.sub continuous_id'
  apply
    (hasDerivAt_reflected_clip_slope j (k / (n : ℝ)) ((k + 1 : ℝ) / n) S e x n
        k).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hl,
    (isOpen_lt hc continuous_const).mem_nhds hr, (isOpen_lt hs continuous_const).mem_nhds hu] with y
    hyl hyr hy
  have hd := hasDerivAt_reflected_clip_cell (fine := fine) hj hn hk hy hyl hyr
  apply HasDerivAt.deriv
  apply hd.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt hs continuous_const).mem_nhds hy] with v hv
  exact heq v hv

/-- On a negative initial part of a subcell, reflection preserves the absolute
curvature integral. The clipped control differences bound its value. -/
theorem reflected_clip_partial_curvature_le {f : ℝ → ℝ} {fine : Finset ℕ} {j k n : ℕ}
    (hj : j < 578560) (hn : n = if j ∈ fine then 128 else 1) (hk : k < n) {e S u : ℝ}
    (heq : ∀ y, S - y < 0 → f y = refinedSplineClipKernel fine e (S - y))
    (hloU : e - 13 / 2 + ((j : ℝ) + (k : ℝ) / n) / 10240 ≤ u)
    (hhiU : u ≤ e - 13 / 2 + ((j : ℝ) + ((k : ℝ) + 1) / n) / 10240) (hneg : u ≤ 0) :
    let a := (k : ℝ) / n
    let b := ((k : ℝ) + 1) / n
    let w : ℝ := 1 / (10240 * n)
    let s := e - 13 / 2 + ((j : ℝ) + a) / 10240
    let c := refinedClipControls j a b
    (∫ x in S - u..S - s, |deriv (deriv f) x|) ≤
      (3 / (w * (6 * 10240 * (10 ^ 15) ^ 2))) *
        (|(c.2.2.1 - c.2.1) - (c.2.1 - c.1)| + |(c.2.2.2 - c.2.2.1) - (c.2.2.1 - c.2.1)|) := by
  let a := (k : ℝ) / n
  let b := ((k : ℝ) + 1) / n
  let w : ℝ := 1 / (10240 * n)
  let s := e - 13 / 2 + ((j : ℝ) + a) / 10240
  have hN : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hw : 0 < w := one_div_pos.mpr (mul_pos (by norm_num only) hN)
  have hs : s + w = e - 13 / 2 + ((j : ℝ) + b) / 10240 := by
    dsimp only [s, w, a, b]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hab : S - u ≤ S - s := sub_le_sub_left hloU S
  let g (u : ℝ) := |refinedClipCurvature j a b ((u - s) / w) / w ^ 2|
  have hEq (x : ℝ) (hx : x ∈ Set.Ioo (S - u) (S - s)) : |deriv (deriv f) x| = g (S - x) := by
    have hlo : s < S - x := by linarith only [hx.2]
    have hxu : S - x < u := by linarith only [hx.1]
    have hhi : S - x < s + w := hxu.trans_le (hs ▸ hhiU)
    have hU : S - x < 0 := hxu.trans_le hneg
    have hl : a < 10240 * (S - x - e + 13 / 2) - j := by
      dsimp only [s] at hlo
      linarith only [hlo]
    have hr : 10240 * (S - x - e + 13 / 2) - j < b := by
      rw [hs] at hhi
      linarith only [hhi]
    rw [(hasDerivAt_clip_cell_deriv hj hn hk heq hU hl hr).deriv]
    change |_| = |refinedClipCurvature j a b ((S - x - s) / w) / w ^ 2|
    have ht : (n : ℝ) * (10240 * (S - x - e + 13 / 2) - j) - k = (S - x - s) / w := by
      dsimp only [s, w, a]
      rw [one_div, div_inv_eq_mul]
      linear_combination div_mul_cancel₀ (k : ℝ) hN.ne'
    rw [ht]
    apply congrArg abs
    dsimp only [w]
    rw [one_div, inv_pow, div_inv_eq_mul, div_inv_eq_mul]
  change (∫ x in S - u..S - s, |deriv (deriv f) x|) ≤ _
  rw [intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume) hab hEq,
    intervalIntegral.integral_comp_sub_left g S, sub_sub_cancel, sub_sub_cancel]
  have hg : Continuous g := by
    rcases he : refinedClipControls j a b with ⟨p, q, r, t⟩
    dsimp only [g, refinedClipCurvature]
    rw [he]
    dsimp only [cubicBernsteinCurvature]
    fun_prop
  apply le_trans _ (refined_clip_physical_curvature_le j a b s hw)
  exact
    intervalIntegral.integral_mono_interval le_rfl hloU (hs ▸ hhiU)
      (Filter.Eventually.of_forall fun x ↦ abs_nonneg _) (hg.intervalIntegrable _ _)

/-- The clipped-control curvature cost of one negative subcell. -/
noncomputable def refinedNegCost (j k : ℕ) : ℝ :=
  let n := (refinedAppendixDivisions j : ℝ)
  let c := refinedClipControls j ((k : ℝ) / n) (((k : ℝ) + 1) / n)
  (3 / (refinedNegWidth j * (6 * 10240 * (10 ^ 15) ^ 2))) *
    (|(c.2.2.1 - c.2.1) - (c.2.1 - c.1)| + |(c.2.2.2 - c.2.2.1) - (c.2.2.1 - c.2.1)|)

/-- On any subcell the reflected curvature model has the full clipped
Bernstein cost as an upper bound. Change variables by reflection and use
the normalized subcell coordinate. No sign restriction on the endpoints
is needed for the model, including the cell crossing zero. -/
theorem refined_neg_cell_curvature_le (S : ℝ) (j k : ℕ) :
    (∫ x in S - (refinedNegNode j k + refinedNegWidth j)..S - refinedNegNode j k,
        |refinedNegRefCurvature S j k x|) ≤
      refinedNegCost j k := by
  let n := (refinedAppendixDivisions j : ℝ)
  let g (v : ℝ) :=
    |refinedClipCurvature j (k / n) ((k + 1) / n) ((v - refinedNegNode j k) / refinedNegWidth j) /
        refinedNegWidth j ^ 2|
  have he (x : ℝ) : |refinedNegRefCurvature S j k x| = g (S - x) := by
    dsimp only [refinedNegRefCurvature, refinedNegRefCoord, g, n]
    rw [refined_neg_coord, refinedNegWidth, one_div, inv_pow, div_inv_eq_mul, div_inv_eq_mul]
  rw [intervalIntegral.integral_congr (fun x _ ↦ he x), intervalIntegral.integral_comp_sub_left g S,
    sub_sub_cancel, sub_sub_cancel]
  exact refined_clip_physical_curvature_le j (k / n) ((k + 1) / n) _ (refined_neg_width_pos j)

/-- Bound the part of the origin subcell up to zero by the entire
subcell. The absolute curvature is continuous and nonnegative there. -/
theorem refined_origin_neg_curvature_le (S : ℝ) :
    (∫ x in S..S - refinedNegNode 66559 0, |refinedNegRefCurvature S 66559 0 x|) ≤
      refinedNegCost 66559 0 := by
  obtain ⟨hl, hr⟩ := refined_neg_origin_mem
  apply le_trans _ (refined_neg_cell_curvature_le S 66559 0)
  exact
    intervalIntegral.integral_mono_interval (sub_le_self S hr)
      (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hl)) le_rfl
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((refined_neg_ref_models S 66559 0).2.1.abs.intervalIntegrable _ _)

/-- Absolute curvature integrals for one negative parent, enumerated in
reflected order. -/
noncomputable def refinedNegParentCurv (S : ℝ) (j : ℕ) : ℝ :=
  let n := refinedAppendixDivisions j
  let a := refinedNegRefNode S j
  ∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), |refinedNegRefCurvature S j (n - 1 - k) x|

/-- Reverse the finite sum of costs to match the reflected subcell order.
The full-cell model estimate holds for every parent index. -/
theorem refined_neg_parent_curv_le (S : ℝ) (j : ℕ) :
    refinedNegParentCurv S j ≤
      ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegCost j k := by
  rw [← Finset.sum_range_reflect (refinedNegCost j)]
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨hl, hr⟩ := refined_neg_ref_node_step S (Finset.mem_range.mp hk)
  rw [Nat.sub_right_comm _ 1 k, hl, hr]
  exact refined_neg_cell_curvature_le S j _

/-- A bound on the negative clipped-control curvature sum controls all of the
negative model integrals in the global cosine estimate. -/
theorem refined_neg_model_budget_le (S : ℝ) :
    (∑ k ∈ Finset.range 66559, refinedNegParentCurv S (66558 - k)) +
        (∫ x in S..S - refinedNegNode 66559 0, |refinedNegRefCurvature S 66559 0 x|) ≤
      (∑ j ∈ Finset.range 66559,
          ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegCost j k) +
        refinedNegCost 66559 0 := by
  rw [show (66558 : ℕ) = 66559 - 1 by decide, Finset.sum_range_reflect]
  exact
    add_le_add (Finset.sum_le_sum fun j _ ↦ refined_neg_parent_curv_le S j)
      (refined_origin_neg_curvature_le S)

end PseudoPrime.PrimeTestBounds.MillerRabin
