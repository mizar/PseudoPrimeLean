/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineBernsteinBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixMassBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineBernsteinBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope

/-! # Negative subcell derivatives and mass for Appendix A -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The clipped Bernstein controls of the selected subcell, in sample product units. -/
noncomputable def refinedClipControls (j : ℕ) (x y : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let (a, b, c, d) := refinedSplineControls j
  (splineLowerControl (cubicBlossom a b c d x x x), splineLowerControl (cubicBlossom a b c d x x y),
    splineLowerControl (cubicBlossom a b c d x y y),
    splineLowerControl (cubicBlossom a b c d y y y))

/-- The derivative of the clipped subcell in its normalized unit coordinate. -/
noncomputable def refinedClipSlope (j : ℕ) (x y t : ℝ) : ℝ :=
  let (a, b, c, d) := refinedClipControls j x y
  cubicBernsteinSlope a b c d t / (6 * 10240 * (10 ^ 15) ^ 2)

/-- The second derivative of the clipped subcell in its normalized unit coordinate. -/
noncomputable def refinedClipCurvature (j : ℕ) (x y t : ℝ) : ℝ :=
  let (a, b, c, d) := refinedClipControls j x y
  cubicBernsteinCurvature a b c d t / (6 * 10240 * (10 ^ 15) ^ 2)

/-- The clipped cubic has the slope determined by its clipped controls. -/
theorem hasDerivAt_refined_clip_subcell (j : ℕ) (x y t : ℝ) :
    HasDerivAt (refinedSplineClipSubcell j x y) (refinedClipSlope j x y t) t := by
  rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
  change HasDerivAt (fun u ↦ refinedSplineClipSubcell j x y u) (refinedClipSlope j x y t) t
  simp only [refinedSplineClipSubcell, refinedClipSlope, refinedClipControls, he]
  exact (hasDerivAt_cubicBernstein _ _ _ _ t).div_const _

/-- The slope of the clipped cubic has the corresponding affine curvature. -/
theorem hasDerivAt_refined_clip_slope (j : ℕ) (x y t : ℝ) :
    HasDerivAt (refinedClipSlope j x y) (refinedClipCurvature j x y t) t := by
  rcases he : refinedClipControls j x y with ⟨a, b, c, d⟩
  change HasDerivAt (fun u ↦ refinedClipSlope j x y u) (refinedClipCurvature j x y t) t
  simp only [refinedClipSlope, refinedClipCurvature, he]
  exact (hasDerivAt_cubicBernsteinSlope _ _ _ _ t).div_const _

/-- Convert the unit-coordinate derivative budget of the actual clipped
subcell to the physical width. The three control differences determine
the slope jumps and the integrated curvature allowance. -/
theorem refined_clip_physical_curvature_le (j : ℕ) (a b s : ℝ) {w : ℝ} (hw : 0 < w) :
    (∫ x in s..s + w, |refinedClipCurvature j a b ((x - s) / w) / w ^ 2|) ≤
      let c := refinedClipControls j a b
      (3 / (w * (6 * 10240 * (10 ^ 15) ^ 2))) *
        (|(c.2.2.1 - c.2.1) - (c.2.1 - c.1)| + |(c.2.2.2 - c.2.2.1) - (c.2.2.1 - c.2.1)|) := by
  rcases he : refinedClipControls j a b with ⟨p, q, r, t⟩
  simp only [refinedClipCurvature, he]
  have h := cubic_physical_curvature_le p q r t s ((6 * 10240 * (10 ^ 15) ^ 2 : ℝ)⁻¹) hw
  rw [abs_of_nonneg (by positivity)] at h
  convert h using 1
  · apply intervalIntegral.integral_congr
    intro x _
    apply congrArg abs
    ring
  · ring

/-- On the physical subcell the mass allowance is the width times the
average absolute value of the four normalized clipped controls. -/
theorem refined_clip_physical_mass_le (j : ℕ) (a b s : ℝ) {w : ℝ} (hw : 0 < w) :
    (∫ x in s..s + w, |refinedSplineClipSubcell j a b ((x - s) / w)|) ≤
      let c := refinedClipControls j a b
      w / (6 * 10240 * (10 ^ 15) ^ 2) * ((|c.1| + |c.2.1| + |c.2.2.1| + |c.2.2.2|) / 4) := by
  rcases he : refinedSplineControls j with ⟨p, q, r, t⟩
  simp only [refinedSplineClipSubcell, refinedClipControls, he]
  have h :=
    cubic_physical_abs_integral_le (splineLowerControl (cubicBlossom p q r t a a a))
      (splineLowerControl (cubicBlossom p q r t a a b))
      (splineLowerControl (cubicBlossom p q r t a b b))
      (splineLowerControl (cubicBlossom p q r t b b b)) s ((6 * 10240 * (10 ^ 15) ^ 2 : ℝ)⁻¹) hw
  rw [abs_of_nonneg (by positivity)] at h
  convert h using 1
  · apply intervalIntegral.integral_congr
    intro x _
    apply congrArg abs
    ring
  · ring

/-- The two physical endpoint slopes are the first and last clipped
control differences multiplied by the same cell-dependent factor. -/
theorem refined_clip_physical_slopes (j : ℕ) (a b : ℝ) (w : ℝ) :
    let c := refinedClipControls j a b
    refinedClipSlope j a b 0 / w = (3 / (w * (6 * 10240 * (10 ^ 15) ^ 2))) * (c.2.1 - c.1) ∧
      refinedClipSlope j a b 1 / w =
        (3 / (w * (6 * 10240 * (10 ^ 15) ^ 2))) * (c.2.2.2 - c.2.2.1) := by
  rcases he : refinedClipControls j a b with ⟨p, q, r, t⟩
  obtain ⟨h₀, h₁⟩ := cubicBernsteinSlope_endpoints p q r t
  simp only [refinedClipSlope, he, h₀, h₁]
  constructor <;> ring

/-- Number of subcells in the Appendix A partition at parent cell j. -/
def refinedAppendixDivisions (j : ℕ) : ℕ := by
  exact if j ∈ refinedGainCells.toFinset then 128 else 1

/-- The coordinate before reflection at the start of a subcell. -/
noncomputable def refinedNegNode (j k : ℕ) : ℝ :=
  155 / 10 ^ 8 - 13 / 2 + ((j : ℝ) + (k : ℝ) / refinedAppendixDivisions j) / 10240

/-- Width of an Appendix A subcell before reflection. -/
noncomputable def refinedNegWidth (j : ℕ) : ℝ :=
  1 / (10240 * (refinedAppendixDivisions j : ℝ))

/-- The parent cell straddling zero keeps its original single subcell. -/
theorem refined_origin_divisions : refinedAppendixDivisions 66559 = 1 := by
  unfold refinedAppendixDivisions
  decide +kernel

/-- Absolute mass allowance for one clipped negative subcell. -/
noncomputable def refinedNegMassCost (j k : ℕ) : ℝ :=
  let n := (refinedAppendixDivisions j : ℝ)
  let c := refinedClipControls j (k / n) ((k + 1) / n)
  refinedNegWidth j / (6 * 10240 * (10 ^ 15) ^ 2) * ((|c.1| + |c.2.1| + |c.2.2.1| + |c.2.2.2|) / 4)

/-- Any initial segment of a negative subcell, including the one
cut off at zero, obeys the full subcell's clipped mass allowance. -/
theorem refined_neg_subcell_mass_le {j k : ℕ} (hj : j < 578560)
    (hk : k < refinedAppendixDivisions j) {u : ℝ} (h₀ : refinedNegNode j k ≤ u)
    (h₁ : u ≤ refinedNegNode j k + refinedNegWidth j) (hu : u ≤ 0) :
    (∫ v in refinedNegNode j k..u, |refinedAppendixEnvelope v|) ≤ refinedNegMassCost j k := by
  let n := refinedAppendixDivisions j
  let s := refinedNegNode j k
  let w := refinedNegWidth j
  let e : ℝ := 155 / 10 ^ 8
  let a := (k : ℝ) / n
  let b := ((k : ℝ) + 1) / n
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hw : 0 < w := by
    dsimp only [w, refinedNegWidth]; positivity
  have hs : s + w = e - 13 / 2 + ((j : ℝ) + b) / 10240 := by
    dsimp only [s, w, refinedNegNode, refinedNegWidth, n, b, e]
    field_simp; ring
  let g (v : ℝ) := |refinedSplineClipSubcell j a b ((v - s) / w)|
  have heq (v : ℝ) (hv : v ∈ Set.Ioo s u) : |refinedAppendixEnvelope v| = g v := by
    let z := 10240 * (v - e + 13 / 2) - j
    have hL : a ≤ z := by
      have h := hv.1
      dsimp only [s, refinedNegNode] at h
      dsimp only [z, a, n, e]
      linarith only [h]
    have hR : z < b := by
      have h : v < s + w := hv.2.trans_le h₁
      rw [hs] at h
      dsimp only [z]
      linarith only [h]
    have hx : ((j : ℝ) + z) / 10240 - 13 / 2 + e = v := by
      dsimp only [z]; ring
    have hv' : v < 0 := hv.2.trans_le hu
    have h :=
      refined_spline_clip_kernel_on_subcell (fine := refinedGainCells.toFinset) hj (n := n) rfl hk
        hL hR (hx ▸ hv')
    rw [hx] at h
    have ht : (n : ℝ) * z - k = (v - s) / w := by
      dsimp only [z, s, w, a, n, e, refinedNegNode, refinedNegWidth]
      field_simp [show (refinedAppendixDivisions j : ℝ) ≠ 0 from hn.ne']
      ring
    rw [ht] at h
    rw [refinedAppendixEnvelope]
    exact congrArg abs h
  have hg : Continuous g := by
    rcases he : refinedSplineControls j with ⟨p, q, r, t⟩
    simp only [g, refinedSplineClipSubcell, he, cubicBernstein]
    fun_prop
  rw [intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume) h₀ heq]
  apply le_trans _ (refined_clip_physical_mass_le j a b s hw)
  exact
    intervalIntegral.integral_mono_interval le_rfl h₀ h₁
      (Filter.Eventually.of_forall fun v ↦ abs_nonneg _) (hg.intervalIntegrable _ _)

private theorem refined_divisions_pos (j : ℕ) : 0 < refinedAppendixDivisions j := by
  unfold refinedAppendixDivisions
  split <;> decide

private theorem refined_neg_node_succ (j k : ℕ) :
    refinedNegNode j (k + 1) = refinedNegNode j k + refinedNegWidth j := by
  have hn : (0 : ℝ) < refinedAppendixDivisions j := Nat.cast_pos.mpr (refined_divisions_pos j)
  simp only [refinedNegNode, refinedNegWidth, Nat.cast_add, Nat.cast_one]
  field_simp [hn.ne']; ring

private theorem refined_neg_parent_succ (j : ℕ) :
    refinedNegNode j (refinedAppendixDivisions j) = refinedNegNode (j + 1) 0 := by
  have hn : (0 : ℝ) < refinedAppendixDivisions j := Nat.cast_pos.mpr (refined_divisions_pos j)
  simp only [refinedNegNode, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, add_zero,
    div_self hn.ne']

private theorem refined_neg_remainder_mass_le {j k : ℕ} (hj : j < 578560)
    (hk : k < refinedAppendixDivisions j) {u : ℝ} (h₀ : refinedNegNode j k ≤ u)
    (h₁ : u ≤ refinedNegNode j k + refinedNegWidth j) (hu : u ≤ 0) :
    (∫ v in refinedNegNode j k..u, |refinedAppendixRemainder v|) ≤ refinedNegMassCost j k := by
  have heq :
    (∫ v in refinedNegNode j k..u, |refinedAppendixRemainder v|) =
      ∫ v in refinedNegNode j k..u, |refinedAppendixEnvelope v| := by
    apply intervalIntegral.integral_congr_Ioo_of_le h₀
    intro v hv
    change |refinedAppendixRemainder v| = |refinedAppendixEnvelope v|
    rw [refinedAppendixRemainder, ite_eq_right (not_le_of_gt (hv.2.trans_le hu)), sub_zero]
  rw [heq]
  exact refined_neg_subcell_mass_le hj hk h₀ h₁ hu

/-- The negative half of the translated support has absolute mass bounded
by the clipped-cell costs, including the initial part of the origin cell. -/
theorem refined_neg_remainder_mass_total_le
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    (∫ v in 155 / 10 ^ 8 - 13 / 2..(0 : ℝ), |refinedAppendixRemainder v|) ≤
      (∑ j ∈ Finset.range 66559,
          ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegMassCost j k) +
        refinedNegMassCost 66559 0 := by
  let F (v : ℝ) := |refinedAppendixRemainder v|
  have hc : Continuous F := (continuous_refined_appendix_remainder hcontrols).abs
  have hstart : refinedNegNode 0 0 = 155 / 10 ^ 8 - 13 / 2 := by norm_num [refinedNegNode]
  have hlast : refinedNegNode 66559 0 ≤ 0 := by norm_num [refinedNegNode]
  have hhi : 0 ≤ refinedNegNode 66559 0 + refinedNegWidth 66559 := by
    norm_num [refinedNegNode, refinedNegWidth, refined_origin_divisions]
  change (∫ v in 155 / 10 ^ 8 - 13 / 2..(0 : ℝ), F v) ≤ _
  rw [← hstart, ←
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (refinedNegNode 0 0) (refinedNegNode 66559 0))
      (hc.intervalIntegrable (refinedNegNode 66559 0) 0)]
  apply add_le_add
  · rw [←
      intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a := fun j ↦
        refinedNegNode j 0) (n := 66559) (fun j _ ↦ hc.intervalIntegrable _ _)]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [← refined_neg_parent_succ, ←
      intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a :=
        refinedNegNode j) (n := refinedAppendixDivisions j) (fun k _ ↦ hc.intervalIntegrable _ _)]
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hn : (0 : ℝ) < refinedAppendixDivisions j := Nat.cast_pos.mpr (refined_divisions_pos j)
    have hkR : ((k + 1 : ℕ) : ℝ) ≤ refinedAppendixDivisions j := by
      exact_mod_cast Nat.succ_le_of_lt hk'
    have hjR : (j : ℝ) ≤ 66558 := by exact_mod_cast (show j ≤ 66558 by omega)
    have hfrac := (div_le_one hn).mpr hkR
    have hneg : refinedNegNode j (k + 1) ≤ 0 := by
      dsimp only [refinedNegNode]
      linarith only [hfrac, hjR]
    have hwidth : 0 ≤ refinedNegWidth j := by
      unfold refinedNegWidth; positivity
    apply refined_neg_remainder_mass_le (by omega : j < 578560) hk' _ _ hneg
    · rw [refined_neg_node_succ]
      exact le_add_of_nonneg_right hwidth
    · rw [refined_neg_node_succ]
  · exact
      refined_neg_remainder_mass_le (by decide)
        (by
          rw [refined_origin_divisions]; decide)
        hlast hhi le_rfl

/-- The allowance for the absolute mass of the reflected test. It combines
the two cell-cost sums with the exponential removed at the origin. -/
noncomputable def refinedRefMassBudget : ℝ :=
  ((∑ j ∈ Finset.range 66559,
        ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegMassCost j k) +
      refinedNegMassCost 66559 0) +
    (∑ k ∈ Finset.range 512001, refinedPosMassCost (66559 + k)) +
    2 * |refinedAppendixJump|

/-- The finite cosine integral is controlled by the sum of the certified
positive and negative mass allowances. -/
theorem refined_reflected_cos_le_mass_at_support {S : ℝ} (hS : 50 + 155 / 10 ^ 8 ≤ S)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (t : ℝ) :
    |∫ x in (0 : ℝ)..(S + 13 / 2 - 155 / 10 ^ 8),
          refinedAppendixRemainder (S - x) * Real.cos (x * t)| ≤
      refinedRefMassBudget :=
  refined_reflected_cos_abs_le hS hcontrols
    (refined_reflected_mass_le hS hcontrols (refined_neg_remainder_mass_total_le hcontrols)
      refined_pos_envelope_mass_le)
    t

/-- The large-tail mass allowance is the allowance at the right support endpoint. -/
theorem refined_reflected_cos_le_mass_budget {S : ℝ} (hS : 53 ≤ S)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (t : ℝ) :
    |∫ x in (0 : ℝ)..(S + 13 / 2 - 155 / 10 ^ 8),
          refinedAppendixRemainder (S - x) * Real.cos (x * t)| ≤
      refinedRefMassBudget :=
  refined_reflected_cos_le_mass_at_support
    ((by norm_num only : (50 + 155 / 10 ^ 8 : ℝ) ≤ 53).trans hS) hcontrols t

end PseudoPrime.PrimeTestBounds.MillerRabin
