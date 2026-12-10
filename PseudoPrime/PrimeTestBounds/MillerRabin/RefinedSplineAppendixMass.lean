/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineTranslatedRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted mass of the selected Appendix A subcells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The Appendix A envelope with the same selected cells before translation. -/
noncomputable def refinedAppendixUnshifted (u : ℝ) : ℝ :=
  refinedSplineClipKernel refinedGainCells.toFinset 0 u

/-- The weighted coarse clip on one subcell uses the parent Bernstein
controls, with the physical coordinate and the original height scale. -/
noncomputable def refinedCoarseClipValue (j : ℕ) (u : ℝ) : ℝ :=
  let (a, b, c, d) := refinedSplineControls j
  cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
      (splineLowerControl d) (10240 * (u + 13 / 2) - (j : ℝ)) /
    (6 * 10240 * (10 ^ 15) ^ 2)

/-- The selected cells end strictly before the clipping boundary. -/
private theorem refined_gain_cell_lt_before_origin {j : ℕ} (hj : j ∈ refinedGainCells) :
    j + 1 < 66560 := by
  have hb : refinedGainCells.all (fun k ↦ decide (k + 1 < 66560)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hb j hj)

/-- The normalized subcell certificate is exactly the gain in the
assembled unshifted Appendix A envelope over the coarse polynomial,
integrated on the corresponding physical interval. -/
private theorem refined_appendix_subcell_gain_eq {j i : ℕ} (hj : j ∈ refinedGainCells)
    (hi : i < 128) :
    let lo : ℝ := -13 / 2 + ((j : ℝ) + (i : ℝ) / 128) / 10240
    refinedSubcellIntegral j i / (128 * 10240 * (6 * 10240 * (10 ^ 15 : ℝ) ^ 2)) =
      ∫ u in lo..lo + 1 / (128 * 10240),
        Real.exp (-u / 2) * (refinedAppendixUnshifted u - refinedCoarseClipValue j u) := by
  let lo : ℝ := -13 / 2 + ((j : ℝ) + (i : ℝ) / 128) / 10240
  let δ : ℝ := 1 / (128 * 10240)
  let q : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
  let f (u : ℝ) := Real.exp (-u / 2) * (refinedAppendixUnshifted u - refinedCoarseClipValue j u)
  change _ = ∫ u in lo..lo + δ, f u
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) f δ lo
  simp only [mul_zero, mul_one, add_zero, smul_eq_mul] at h
  rw [← h]
  have harg (t : ℝ) : lo + δ * t = ((j : ℝ) + ((i : ℝ) + t) / 128) / 10240 - 13 / 2 := by
    dsimp only [lo, δ]
    ring
  have hs (t : ℝ) : 10240 * (lo + δ * t + 13 / 2) - (j : ℝ) = ((i : ℝ) + t) / 128 := by
    rw [harg]
    ring
  have hreal : (j : ℝ) + 1 < 66560 := by exact_mod_cast refined_gain_cell_lt_before_origin hj
  have hj' : j < 578560 :=
    (Nat.lt_succ_self j).trans ((refined_gain_cell_lt_before_origin hj).trans (by decide))
  have hselected : (128 : ℕ) = if j ∈ refinedGainCells.toFinset then 128 else 1 := by
    rw [ite_eq_left (List.mem_toFinset.mpr hj)]
  have hi' : (i : ℝ) + 1 ≤ 128 := by exact_mod_cast Nat.succ_le_of_lt hi
  have henv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    refinedAppendixUnshifted (lo + δ * t) =
      refinedSplineClipSubcell j ((i : ℝ) / 128) (((i : ℝ) + 1) / 128) t := by
    have hu : ((j : ℝ) + ((i : ℝ) + t) / 128) / 10240 - 13 / 2 + 0 < 0 := by
      linarith only [ht.2, hi', hreal]
    have hh :=
      refined_spline_clip_kernel_on_closed hj' hselected hi (s := ((i : ℝ) + t) / 128) (e := 0)
        (by linarith only [ht.1]) (by linarith only [ht.2]) hu
    norm_num only [Nat.cast_ofNat, add_zero] at hh
    rw [show (128 : ℝ) * (((i : ℝ) + t) / 128) - i = t by ring] at hh
    simpa only [refinedAppendixUnshifted, harg] using hh
  have he : refinedSubcellIntegral j i = q * ∫ t in (0 : ℝ)..1, f (lo + δ * t) := by
    rcases hc : refinedSplineControls j with ⟨a, b, c, d⟩
    rw [refinedSubcellIntegral, hc, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using ht
    dsimp only [f]
    rw [henv t ht', refinedSplineClipSubcell, refinedCoarseClipValue, hc, hs, harg]
    dsimp only [q]
    have hcoord : (1 - t) * ((i : ℝ) / 128) + t * (((i : ℝ) + 1) / 128) = ((i : ℝ) + t) / 128 := by
      ring
    simp only [hcoord]
    rw [show
        -(-13 / 2 + ((j : ℝ) + ((i : ℝ) + t) / 128) / 10240) / 2 =
          -(((j : ℝ) + ((i : ℝ) + t) / 128) / 10240 - 13 / 2) / 2
        by ring]
    ring
  rw [he]
  dsimp only [δ, q]
  ring

/-- Sum the physical weighted gains over all 128 subdivisions of
each of the selected Appendix A cells. -/
noncomputable def refinedAppendixGain : ℝ :=
  (refinedGainCells.map fun (j : ℕ) ↦
      ((List.range 128).map fun (i : ℕ) ↦
          let lo : ℝ := -13 / 2 + ((j : ℝ) + (i : ℝ) / 128) / 10240
          ∫ u in lo..lo + 1 / (128 * 10240),
            Real.exp (-u / 2) * (refinedAppendixUnshifted u - refinedCoarseClipValue j u)).sum).sum

/-- The certified refinement integral is the gain in the assembled
unshifted Appendix A envelope itself. -/
theorem refined_appendix_gain_eq : refinedSplineGainIntegral = refinedAppendixGain := by
  unfold refinedSplineGainIntegral refinedAppendixGain
  let den : ℝ := 128 * 10240 * (6 * 10240 * (10 ^ 15 : ℝ) ^ 2)
  rw [div_eq_mul_inv _ den, ← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [← div_eq_mul_inv]
  exact refined_appendix_subcell_gain_eq hj (List.mem_range.mp hi)

/-- The rational certificate bounds the actual gain in the selected
Appendix A cells from below. -/
theorem refined_appendix_mass_gain_le : (refinedSplineMassGain : ℝ) ≤ refinedAppendixGain :=
  refined_spline_mass_gain_le.trans_eq refined_appendix_gain_eq

/-- On a selected parent cell, sum the weighted gains of its 128 subcells
to obtain the weighted gain over the full cell. -/
private theorem refined_appendix_parent_gain_eq {j : ℕ} (hj : j ∈ refinedGainCells) :
    let knot (i : ℕ) : ℝ := -13 / 2 + ((j : ℝ) + (i : ℝ) / 128) / 10240
    let gain (u : ℝ) :=
      Real.exp (-u / 2) * (refinedAppendixUnshifted u - refinedCoarseClipValue j u)
    (∑ i ∈ Finset.range 128, ∫ u in knot i..knot (i + 1), gain u) =
      ∫ u in knot 0..knot 128, gain u := by
  intro knot gain
  have hj' : j < 578560 :=
    (Nat.lt_succ_self j).trans ((refined_gain_cell_lt_before_origin hj).trans (by decide))
  have hjR : (j : ℝ) + 1 < 66560 := by exact_mod_cast refined_gain_cell_lt_before_origin hj
  have hneg : ((j : ℝ) + 1) / 10240 - 13 / 2 + 0 < 0 := by linarith only [hjR]
  have hbound (i : ℕ) (hi : i ≤ 128) :
    knot i ∈ Set.Icc ((j : ℝ) / 10240 - 13 / 2 + 0) (((j : ℝ) + 1) / 10240 - 13 / 2 + 0) := by
    have hiR : (i : ℝ) ≤ 128 := by exact_mod_cast hi
    have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    exact
      ⟨by
        dsimp only [knot]; linarith only [hi0], by
        dsimp only [knot]; linarith only [hiR]⟩
  have hc : Continuous (refinedCoarseClipValue j) := by
    rcases h : refinedSplineControls j with ⟨a, b, c, d⟩
    unfold refinedCoarseClipValue
    rw [h]
    simp only [cubicBernstein]
    fun_prop
  have he : Continuous (fun u : ℝ ↦ Real.exp (-u / 2)) := by fun_prop
  have hg :=
    he.continuousOn.mul
      ((continuousOn_refined_spline_clip_physical (fine := refinedGainCells.toFinset) hj' hneg).sub
        hc.continuousOn)
  refine intervalIntegral.sum_integral_adjacent_intervals fun i hi ↦ ?_
  have hle : knot i ≤ knot (i + 1) := by
    dsimp only [knot]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only
  exact
    (hg.mono
          (Set.Icc_subset_Icc (hbound i hi.le).1 (hbound (i + 1) hi).2)).intervalIntegrable_of_Icc
      hle

/-- A list range and the corresponding finite set sum the same cell values. -/
private theorem refined_sum_range_eq (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.sum_nil, Finset.range_zero, Finset.sum_empty]
  | succ n
    ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- The weighted gains integrated over the full selected parent cells. -/
noncomputable def refinedAppendixParentGain : ℝ :=
  (refinedGainCells.map fun (j : ℕ) ↦
      ∫ u in (j : ℝ) / 10240 - 13 / 2..((j : ℝ) + 1) / 10240 - 13 / 2,
        Real.exp (-u / 2) * (refinedAppendixUnshifted u - refinedCoarseClipValue j u)).sum

/-- The subcell gain equals the gain integrated over the full parent cells. -/
theorem refined_appendix_gain_parent_eq : refinedAppendixGain = refinedAppendixParentGain := by
  unfold refinedAppendixGain refinedAppendixParentGain
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [refined_sum_range_eq]
  convert refined_appendix_parent_gain_eq hj using 1
  · apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [Nat.cast_add, Nat.cast_one,
      show
        -13 / 2 + ((j : ℝ) + ((i : ℝ) + 1) / 128) / 10240 =
          -13 / 2 + ((j : ℝ) + (i : ℝ) / 128) / 10240 + 1 / (128 * 10240)
        by ring]
  · norm_num only [Nat.cast_zero, Nat.cast_ofNat, zero_div, add_zero]
    congr 1 <;> ring

/-- The local coordinate in a physical cell runs from zero to one. -/
private theorem refined_coordinate_mem {j : ℕ} {u : ℝ}
    (hu : u ∈ Set.Icc (refinedConvKnot j) (refinedConvKnot (j + 1))) :
    10240 * (u + 13 / 2) - (j : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hl := hu.1
  have hr := hu.2
  simp only [refinedConvKnot, Nat.cast_add, Nat.cast_one] at hl hr
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

/-- On a negative parent cell without refinement, the floor-selected
envelope equals the coarse clipped polynomial up to the right endpoint. -/
private theorem refined_appendix_coarse_eq {j : ℕ} (hj : j < 66560)
    (hf : j ∉ refinedGainCells.toFinset) {u : ℝ}
    (hu : u ∈ Set.Ico (refinedConvKnot j) (refinedConvKnot (j + 1))) :
    refinedAppendixUnshifted u = refinedCoarseClipValue j u := by
  let s := 10240 * (u + 13 / 2) - (j : ℝ)
  have hs :=
    refined_coordinate_mem
      (show u ∈ Set.Icc (refinedConvKnot j) (refinedConvKnot (j + 1)) from ⟨hu.1, hu.2.le⟩)
  have hr := hu.2
  simp only [refinedConvKnot, Nat.cast_add, Nat.cast_one] at hr
  have hs' : s < 1 := by
    dsimp only [s]; linarith only [hr]
  have hu' : ((j : ℝ) + s) / 10240 - 13 / 2 + 0 = u := by
    dsimp only [s]; ring
  have hj' : (j : ℝ) + 1 ≤ 66560 := by exact_mod_cast Nat.succ_le_of_lt hj
  have hn : (1 : ℕ) = if j ∈ refinedGainCells.toFinset then 128 else 1 := (ite_eq_right hf).symm
  have hh :=
    refined_spline_clip_kernel_on_subcell (e := 0) (k := 0) (s := s)
      (hj.trans (by decide : 66560 < 578560)) hn (by decide)
      (by simpa only [Nat.cast_zero, Nat.cast_one, zero_div] using hs.1)
      (by simpa only [Nat.cast_zero, Nat.cast_one, zero_add, div_one] using hs')
      (by
        rw [hu']; linarith only [hr, hj'])
  simp only [hu', Nat.cast_zero, Nat.cast_one, zero_add, div_one, one_mul, sub_zero] at hh
  rw [refinedAppendixUnshifted, hh, refinedSplineClipSubcell, refinedCoarseClipValue]
  rcases refinedSplineControls j with ⟨a, b, c, d⟩
  norm_num only [s, cubicBlossom, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add]

/-- The integration interval of a parent cell is oriented from left to right. -/
private theorem refined_knot_le_succ (j : ℕ) : refinedConvKnot j ≤ refinedConvKnot (j + 1) := by
  simp only [refinedConvKnot, Nat.cast_add, Nat.cast_one]
  linarith only

/-- An unrefined negative cell contributes precisely its coarse base mass.
The endpoint at zero can be excluded without changing the integral. -/
private theorem refined_appendix_coarse_cell_eq {j : ℕ} (hj : j < 66560)
    (hf : j ∉ refinedGainCells.toFinset) :
    (∫ u in refinedConvKnot j..refinedConvKnot (j + 1),
        Real.exp (-u / 2) * refinedAppendixUnshifted u) =
      refinedBaseCell true j := by
  unfold refinedBaseCell
  rcases h : refinedSplineControls j with ⟨a, b, c, d⟩
  simp only [ite_true]
  apply intervalIntegral.integral_congr_Ioo_of_le (refined_knot_le_succ j)
  intro u hu
  dsimp only
  rw [refined_appendix_coarse_eq hj hf ⟨hu.1.le, hu.2⟩, refinedCoarseClipValue, h]

/-- Nonnegative cells use the original convolution, so their exact
weighted masses are the unclipped base masses. -/
theorem refined_appendix_positive_cell_eq {j : ℕ} (hj₀ : 66560 ≤ j) (hj₁ : j < 578560) :
    (∫ u in refinedConvKnot j..refinedConvKnot (j + 1),
        Real.exp (-u / 2) * refinedAppendixUnshifted u) =
      refinedBaseCell false j := by
  unfold refinedBaseCell
  rcases h : refinedSplineControls j with ⟨a, b, c, d⟩
  simp only [Bool.false_eq_true, ite_false]
  apply intervalIntegral.integral_congr_Ioo_of_le (refined_knot_le_succ j)
  intro u hu
  let s := 10240 * (u + 13 / 2) - (j : ℝ)
  have hs :=
    refined_coordinate_mem
      (show u ∈ Set.Icc (refinedConvKnot j) (refinedConvKnot (j + 1)) from ⟨hu.1.le, hu.2.le⟩)
  have hjR : (66560 : ℝ) ≤ j := by exact_mod_cast hj₀
  have hl := hu.1
  have hpos : 0 ≤ u := by
    unfold refinedConvKnot at hl; linarith only [hjR, hl]
  have hcoord : ((j : ℝ) + s) / 10240 - 13 / 2 = u := by
    dsimp only [s]; ring
  have he := integral_refined_spline_cell hj₁ hs.1 hs.2
  rw [hcoord, h] at he
  dsimp only
  rw [refinedAppendixUnshifted, refined_spline_clip_kernel_eq hpos, refinedSplineTranslatedKernel,
    sub_zero, he]

/-- On a selected cell the weighted gain is the difference between
the refined envelope mass and the coarse clipped mass. -/
private theorem refined_appendix_selected_cell_eq {j : ℕ} (hj : j ∈ refinedGainCells) :
    (∫ u in refinedConvKnot j..refinedConvKnot (j + 1),
        Real.exp (-u / 2) * (refinedAppendixUnshifted u - refinedCoarseClipValue j u)) =
      (∫ u in refinedConvKnot j..refinedConvKnot (j + 1),
          Real.exp (-u / 2) * refinedAppendixUnshifted u) -
        refinedBaseCell true j := by
  have hj' : j < 578560 :=
    (Nat.lt_succ_self j).trans ((refined_gain_cell_lt_before_origin hj).trans (by decide))
  have hR : (j : ℝ) + 1 < 66560 := by exact_mod_cast refined_gain_cell_lt_before_origin hj
  have hn : ((j : ℝ) + 1) / 10240 - 13 / 2 + 0 < 0 := by linarith only [hR]
  have henv :
    ContinuousOn refinedAppendixUnshifted
      (Set.Icc (refinedConvKnot j) (refinedConvKnot (j + 1))) := by
    unfold refinedAppendixUnshifted
    simpa only [refinedConvKnot, Nat.cast_add, Nat.cast_one, add_zero] using
      continuousOn_refined_spline_clip_physical (fine := refinedGainCells.toFinset) hj' hn
  have he : Continuous (fun u : ℝ ↦ Real.exp (-u / 2)) := by fun_prop
  have hc : Continuous (refinedCoarseClipValue j) := by
    rcases h : refinedSplineControls j with ⟨a, b, c, d⟩
    unfold refinedCoarseClipValue
    rw [h]
    simp only [cubicBernstein]
    fun_prop
  simp only [mul_sub]
  have h₁ :
    IntervalIntegrable (fun u ↦ Real.exp (-u / 2) * refinedAppendixUnshifted u) MeasureTheory.volume
      (refinedConvKnot j) (refinedConvKnot (j + 1)) :=
    (he.continuousOn.mul henv).intervalIntegrable_of_Icc (refined_knot_le_succ j)
  have h₂ :
    IntervalIntegrable (fun u ↦ Real.exp (-u / 2) * refinedCoarseClipValue j u) MeasureTheory.volume
      (refinedConvKnot j) (refinedConvKnot (j + 1)) :=
    (he.mul hc).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h₁ h₂]
  congr 1

/-- The sum of the unshifted negative cell masses is the coarse mass on
that side plus the gains from the selected cells. -/
theorem refined_appendix_negative_cells_eq :
    (∑ j ∈ Finset.range 66560,
        ∫ u in refinedConvKnot j..refinedConvKnot (j + 1),
          Real.exp (-u / 2) * refinedAppendixUnshifted u) =
      (∑ j ∈ Finset.range 66560, refinedBaseCell true j) + refinedAppendixParentGain := by
  let mass (j : ℕ) :=
    ∫ u in refinedConvKnot j..refinedConvKnot (j + 1),
      Real.exp (-u / 2) * refinedAppendixUnshifted u
  have hsub : refinedGainCells.toFinset ⊆ Finset.range 66560 := by
    intro j hj
    exact
      Finset.mem_range.mpr
        ((Nat.lt_succ_self j).trans (refined_gain_cell_lt_before_origin (List.mem_toFinset.mp hj)))
  have hgain :
    refinedAppendixParentGain =
      ∑ j ∈ refinedGainCells.toFinset, (mass j - refinedBaseCell true j) := by
    unfold refinedAppendixParentGain
    rw [List.sum_toFinset _ (by decide +kernel : refinedGainCells.Nodup)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    simpa only [mass, refinedConvKnot, Nat.cast_add, Nat.cast_one] using
      refined_appendix_selected_cell_eq hj
  rw [hgain,
    Finset.sum_subset hsub
      (fun j hj hf ↦ sub_eq_zero.mpr (refined_appendix_coarse_cell_eq (Finset.mem_range.mp hj) hf)),
    Finset.sum_sub_distrib]
  exact (add_sub_cancel _ _).symm

/-- The negative half of the unshifted weighted integral decomposes
into the coarse cell masses and the selected refinement gain. -/
private theorem refined_appendix_negative_mass :
    IntervalIntegrable (fun u ↦ Real.exp (-u / 2) * refinedAppendixUnshifted u) MeasureTheory.volume
        (-13 / 2) 0 ∧
      (∫ u in (-13 / 2 : ℝ)..0, Real.exp (-u / 2) * refinedAppendixUnshifted u) =
        (∑ j ∈ Finset.range 66560, refinedBaseCell true j) + refinedAppendixParentGain := by
  have hcell (j : ℕ) (hj : j < 66560) :
    IntervalIntegrable (fun u ↦ Real.exp (-u / 2) * refinedAppendixUnshifted u) MeasureTheory.volume
      (refinedConvKnot j) (refinedConvKnot (j + 1)) := by
    have he : Continuous (fun u : ℝ ↦ Real.exp (-u / 2)) := by fun_prop
    by_cases hf : j ∈ refinedGainCells.toFinset
    · have hR : (j : ℝ) + 1 < 66560 := by
        exact_mod_cast refined_gain_cell_lt_before_origin (List.mem_toFinset.mp hf)
      have hn : ((j : ℝ) + 1) / 10240 - 13 / 2 + 0 < 0 := by linarith only [hR]
      unfold refinedAppendixUnshifted
      have h :=
        continuousOn_refined_spline_clip_physical (fine := refinedGainCells.toFinset)
          (hj.trans (by decide : 66560 < 578560)) hn
      simp only [add_zero] at h
      exact
        (he.continuousOn.mul
              (by
                simpa only [refinedConvKnot, Nat.cast_add, Nat.cast_one] using
                  h)).intervalIntegrable_of_Icc
          (refined_knot_le_succ j)
    · have hc : Continuous (refinedCoarseClipValue j) := by
        rcases h : refinedSplineControls j with ⟨a, b, c, d⟩
        unfold refinedCoarseClipValue
        rw [h]
        simp only [cubicBernstein]
        fun_prop
      apply
        ((he.mul hc).intervalIntegrable (refinedConvKnot j) (refinedConvKnot (j + 1))).congr_uIoo
      rw [Set.uIoo_of_le (refined_knot_le_succ j)]
      intro u hu
      change
        Real.exp (-u / 2) * refinedCoarseClipValue j u =
          Real.exp (-u / 2) * refinedAppendixUnshifted u
      rw [refined_appendix_coarse_eq hj hf ⟨hu.1.le, hu.2⟩]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hcell
  have h₀ : refinedConvKnot 0 = -13 / 2 := by norm_num [refinedConvKnot]
  have h₁ : refinedConvKnot 66560 = 0 := by norm_num [refinedConvKnot]
  rw [h₀, h₁] at hsum
  exact
    ⟨h₀ ▸ h₁ ▸ IntervalIntegrable.trans_iterate hcell,
      hsum.symm.trans refined_appendix_negative_cells_eq⟩

/-- On `[0, 50]` the unshifted envelope has exactly the sum of the
unclipped base masses of its 512,000 nonnegative cells. -/
private theorem refined_appendix_positive_mass :
    IntervalIntegrable (fun u ↦ Real.exp (-u / 2) * refinedAppendixUnshifted u) MeasureTheory.volume
        0 50 ∧
      (∫ u in 0..(50 : ℝ), Real.exp (-u / 2) * refinedAppendixUnshifted u) =
        ∑ j ∈ Finset.range 512000, refinedBaseCell false (66560 + j) := by
  let knot (j : ℕ) := refinedConvKnot (66560 + j)
  let f (u : ℝ) := Real.exp (-u / 2) * refinedAppendixUnshifted u
  let g (u : ℝ) := Real.exp (-u / 2) * ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t)
  have hg : Continuous g := by
    have hF := continuous_refined_self_convolution
    unfold g
    exact (by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (-u / 2))).mul hF
  have hcell (j : ℕ) (_ : j < 512000) :
    IntervalIntegrable f MeasureTheory.volume (knot j) (knot (j + 1)) := by
    have hle : knot j ≤ knot (j + 1) := refined_knot_le_succ (66560 + j)
    apply (hg.intervalIntegrable (knot j) (knot (j + 1))).congr_uIoo
    rw [Set.uIoo_of_le hle]
    intro u hu
    have hleft := hu.1
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    norm_num only [knot, refinedConvKnot, Nat.cast_add, Nat.cast_ofNat] at hleft
    have hus : 0 ≤ u := by linarith only [hleft, hj]
    dsimp only [f, g, refinedAppendixUnshifted]
    rw [refined_spline_clip_kernel_eq hus, refinedSplineTranslatedKernel, sub_zero]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hcell
  have h₀ : knot 0 = 0 := by norm_num [knot, refinedConvKnot]
  have h₁ : knot 512000 = 50 := by norm_num [knot, refinedConvKnot]
  rw [h₀, h₁] at hsum
  refine
    ⟨h₀ ▸ h₁ ▸ IntervalIntegrable.trans_iterate hcell,
      hsum.symm.trans (Finset.sum_congr rfl fun j hj ↦ ?_)⟩
  exact
    refined_appendix_positive_cell_eq (Nat.le_add_right _ _)
      (Nat.add_lt_add_left (Finset.mem_range.mp hj) 66560)

/-- The unshifted Appendix A integral equals the coarse grid mass plus
the weighted gains on its selected parent cells. -/
theorem refined_appendix_unshifted_mass_eq :
    (∫ u in (-13 / 2 : ℝ)..50, Real.exp (-u / 2) * refinedAppendixUnshifted u) =
      ((∑ j ∈ Finset.range 66560, refinedBaseCell true j) +
          ∑ j ∈ Finset.range 512000, refinedBaseCell false (66560 + j)) +
        refinedAppendixParentGain := by
  rw [←
    intervalIntegral.integral_add_adjacent_intervals refined_appendix_negative_mass.1
      refined_appendix_positive_mass.1,
    refined_appendix_negative_mass.2, refined_appendix_positive_mass.2, add_right_comm]

/-- The integer Horner bound and rational gain certificate jointly bound
the unshifted weighted integral of the Appendix A envelope. -/
theorem refined_appendix_unshifted_mass_lower :
    (refinedMassFixedInterval.lower : ℝ) / refinedMassScale / (18 * 10240 ^ 2 * (10 ^ 15) ^ 2) +
        (refinedSplineMassGain : ℝ) ≤
      ∫ u in (-13 / 2 : ℝ)..50, Real.exp (-u / 2) * refinedAppendixUnshifted u := by
  rw [refined_appendix_unshifted_mass_eq, ← refined_appendix_gain_parent_eq]
  exact add_le_add refined_mass_fixed_sum_lower refined_appendix_mass_gain_le

/-- The left edge has the zero value of the original convolution. -/
private theorem refined_appendix_left_zero :
    refinedAppendixEnvelope (155 / 10 ^ 8 - 13 / 2) = 0 := by
  have hk : (0 : ℕ) < (if 0 ∈ refinedGainCells.toFinset then 128 else 1) := by split <;> decide
  have h :=
    refined_spline_clip_kernel_at_left (fine := refinedGainCells.toFinset) (j := 0) (k := 0) (e :=
      155 / 10 ^ 8) (by decide) rfl hk
      (by
        simp only [Nat.cast_zero, zero_div, add_zero]
        norm_num only)
  simp only [Nat.cast_zero, zero_div, add_zero, zero_add, sub_eq_add_neg] at h ⊢
  have hz : refinedSplineTranslatedKernel (155 / 10 ^ 8) (-(13 / 2) + 155 / 10 ^ 8) = 0 :=
    refined_spline_translated_kernel_zero (Or.inl (by norm_num only))
  rw [hz, splineLowerControl, neg_zero, zero_div, min_self] at h
  rw [add_comm]
  exact h

/-- Within the last negative cell, the unshifted envelope is minus one
third of the convolution when the four boundary controls are positive. -/
private theorem refined_appendix_unshifted_last {u : ℝ} (hl : -(155 / 10 ^ 8) ≤ u) (hr : u < 0)
    (hc :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    refinedAppendixUnshifted u = -refinedSplineTranslatedKernel 0 u / 3 := by
  have hf : 66559 ∉ refinedGainCells.toFinset := by
    rw [List.mem_toFinset]; decide +kernel
  have hu : u ∈ Set.Ico (refinedConvKnot 66559) (refinedConvKnot (66559 + 1)) := by
    norm_num only [refinedConvKnot, Nat.cast_ofNat, Nat.cast_add]
    exact ⟨by linarith only [hl], by linarith only [hr]⟩
  let s := 10240 * (u + 13 / 2) - (66559 : ℝ)
  have hs :=
    refined_coordinate_mem
      (show u ∈ Set.Icc (refinedConvKnot 66559) (refinedConvKnot (66559 + 1)) from ⟨hu.1, hu.2.le⟩)
  change s ∈ Set.Icc (0 : ℝ) 1 at hs
  have h := integral_refined_spline_cell (by decide : 66559 < 578560) hs.1 hs.2
  have harg : ((66559 : ℕ) + s) / 10240 - 13 / 2 = u := by
    norm_num only [s, Nat.cast_ofNat]
    ring
  rw [hc] at h
  dsimp only at h
  rw [harg] at h
  rw [refined_appendix_coarse_eq (by decide) hf hu, refinedSplineTranslatedKernel, sub_zero, h]
  have hwhole := whole_clip_of_nonneg hc (by decide) (by decide) (by decide) (by decide) s
  rw [refinedSplineClipSubcell, hc] at hwhole
  simpa only [refinedCoarseClipValue, hc, cubicBlossom, sub_zero, sub_self, zero_mul, mul_zero,
    one_mul, mul_one, zero_add, add_zero, s, Nat.cast_ofNat] using hwhole

/-- Translating the assembled envelope changes its weighted mass by the
exponential scale and the integral where the clipping boundary moves. -/
theorem refined_appendix_mass_translation
    (hc :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    let e : ℝ := 155 / 10 ^ 8
    refinedAppendixMass =
      Real.exp (-e / 2) *
        ((∫ u in (-13 / 2 : ℝ)..50, Real.exp (-u / 2) * refinedAppendixUnshifted u) +
          ∫ u in -e..0, Real.exp (-u / 2) * (4 / 3 * refinedSplineTranslatedKernel 0 u)) := by
  intro e
  let a : ℝ := -13 / 2
  let f (u : ℝ) := Real.exp (-u / 2) * refinedAppendixUnshifted u
  let g (u : ℝ) := Real.exp (-u / 2) * refinedSplineTranslatedKernel 0 u
  let H (u : ℝ) := Real.exp (-u / 2) * refinedAppendixEnvelope (u + e)
  have he : 0 ≤ e := by norm_num only [e]
  have hae : a ≤ -e := by norm_num only [a, e]
  have h₀ : -e ≤ 0 := neg_nonpos.mpr he
  have h₅ : (0 : ℝ) ≤ 50 := by norm_num only
  have hg : Continuous g := by
    have hF := continuous_refined_self_convolution
    have hF' : Continuous (refinedSplineTranslatedKernel 0) := by
      unfold refinedSplineTranslatedKernel
      simpa only [sub_zero] using hF
    exact (by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (-u / 2))).mul hF'
  have hneg (u : ℝ) (hu : u < -e) : H u = f u := by
    have hu' : ¬0 ≤ u + e := by linarith only [hu]
    have hu₀ : ¬0 ≤ u := (hu.trans_le h₀).not_ge
    simp only [H, f, refinedAppendixEnvelope, refinedAppendixUnshifted, refinedSplineClipKernel,
      ite_eq_right hu', ite_eq_right hu₀, add_sub_cancel_right, sub_zero, e]
  have hpos (u : ℝ) (hu : -e ≤ u) : H u = g u := by
    have hu' : 0 ≤ u + e := by linarith only [hu]
    simp only [H, g, refinedAppendixEnvelope, refined_spline_clip_kernel_eq hu',
      refinedSplineTranslatedKernel, add_sub_cancel_right, sub_zero, e]
  have hfn : IntervalIntegrable f MeasureTheory.volume a (-e) :=
    refined_appendix_negative_mass.1.mono_set
      (by
        rw [Set.uIcc_of_le hae, Set.uIcc_of_le (hae.trans h₀)]
        exact Set.Icc_subset_Icc le_rfl h₀)
  have hfm : IntervalIntegrable f MeasureTheory.volume (-e) 0 :=
    refined_appendix_negative_mass.1.mono_set
      (by
        rw [Set.uIcc_of_le h₀, Set.uIcc_of_le (hae.trans h₀)]
        exact Set.Icc_subset_Icc hae le_rfl)
  have hleft : (∫ u in a..-e, H u) = ∫ u in a..-e, f u :=
    intervalIntegral.integral_congr_Ioo_of_le hae fun u hu ↦ hneg u hu.2
  have hright : (∫ u in -e..50, H u) = ∫ u in -e..50, g u :=
    intervalIntegral.integral_congr_Ioo_of_le (h₀.trans h₅) fun u hu ↦ hpos u hu.1.le
  have hHn : IntervalIntegrable H MeasureTheory.volume a (-e) := by
    apply hfn.congr_uIoo
    rw [Set.uIoo_of_le hae]
    exact fun u hu ↦ (hneg u hu.2).symm
  have hHp : IntervalIntegrable H MeasureTheory.volume (-e) 50 := by
    apply (hg.intervalIntegrable _ _).congr_uIoo
    rw [Set.uIoo_of_le (h₀.trans h₅)]
    exact fun u hu ↦ (hpos u hu.1.le).symm
  have hfpos : (∫ u in 0..50, f u) = ∫ u in 0..50, g u := by
    apply intervalIntegral.integral_congr_Ioo_of_le h₅
    intro u hu
    simp only [f, g, refinedAppendixUnshifted, refined_spline_clip_kernel_eq hu.1.le]
  have hcorr :
    (∫ u in -e..0, Real.exp (-u / 2) * (4 / 3 * refinedSplineTranslatedKernel 0 u)) =
      (∫ u in -e..0, g u) - ∫ u in -e..0, f u := by
    rw [← intervalIntegral.integral_sub (hg.intervalIntegrable (-e) 0) hfm]
    apply intervalIntegral.integral_congr_Ioo_of_le h₀
    intro u hu
    dsimp only [g, f]
    rw [refined_appendix_unshifted_last hu.1.le hu.2 hc]
    ring
  have hsupp :
    Function.support (fun u ↦ Real.exp (-u / 2) * refinedAppendixEnvelope u) ⊆
      Set.Ioc (a + e) (50 + e) := by
    intro u hu
    have hne : refinedAppendixEnvelope u ≠ 0 := by
      intro hz
      exact
        hu
          (by
            dsimp only; rw [hz, mul_zero])
    refine ⟨?_, ?_⟩
    · by_contra! hn
      rcases lt_or_eq_of_le hn with hh | hh
      · exact
          hne
            (refined_appendix_envelope_zero_left
              (by
                dsimp only [a, e] at hh
                linarith only [hh]))
      · exact
          hne
            (hh.symm ▸
              (show refinedAppendixEnvelope (a + e) = 0
                by
                rw [show a + e = 155 / 10 ^ 8 - 13 / 2 by
                    dsimp only [a, e]; ring]
                exact refined_appendix_left_zero))
    · by_contra! hn
      exact
        hne
          (refined_spline_clip_kernel_zero
            (Or.inr
              (by
                dsimp only [e] at hn
                linarith only [hn])))
  have hshift : refinedAppendixMass = Real.exp (-e / 2) * ∫ u in a..50, H u := by
    unfold refinedAppendixMass
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp, ←
      intervalIntegral.integral_comp_add_right _ e, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [H]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  change refinedAppendixMass = _ * ((∫ u in a..50, f u) + _)
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals hHn hHp, hleft, hright, ←
    intervalIntegral.integral_add_adjacent_intervals refined_appendix_negative_mass.1
      refined_appendix_positive_mass.1,
    ← intervalIntegral.integral_add_adjacent_intervals hfn hfm, hfpos, hcorr, ←
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-e) 0)
      (hg.intervalIntegrable 0 50)]
  ring

/-- The Appendix A envelope and the pointwise clip have the same
translation correction. The offset in their unshifted masses therefore
scales by the exponential translation factor. -/
theorem refined_appendix_translated_ratio_lower {N : ℝ} (hN : 0 ≤ N) (hNmax : N ≤ 2.136181259672741)
    (hc :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hbase :
      1.28285503593114652655 * N ≤
        ∫ u in (-13 / 2 : ℝ)..50, Real.exp (-u / 2) * refinedAppendixUnshifted u) :
    1.2828550359318288975508 * N < refinedAppendixMass := by
  let e : ℝ := 155 / 10 ^ 8
  let F (u : ℝ) := ∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - v)
  let A := ∫ u in (-13 / 2 : ℝ)..50, Real.exp (-u / 2) * refinedAppendixUnshifted u
  let B := splineTranslatedMass F (-13 / 2) 50 0
  have hF : Continuous F := continuous_refined_self_convolution
  have hkernel (u : ℝ) : refinedSplineTranslatedKernel 0 u = F u := by
    simp only [F, refinedSplineTranslatedKernel, sub_zero]
  have hcorr :
    (∫ u in -e..0, Real.exp (-u / 2) * (4 / 3 * F u)) =
      ∫ u in -e..0, Real.exp (-u / 2) * (F u - splineLowerControl (F u)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num only [e])
    intro u hu
    have h := refined_spline_clip_kernel_le (fine := refinedGainCells.toFinset) (e := 0) hu.2
    change refinedAppendixUnshifted u ≤ _ at h
    rw [refined_appendix_unshifted_last hu.1.le hu.2 hc, hkernel] at h
    have hclip : splineLowerControl (F u) = -F u / 3 := le_antisymm (min_le_right _ _) h
    dsimp only
    rw [hclip]
    ring
  have hoff : B + (A - B) = A := by ring
  have hr :=
    refined_translated_ratio_with_offset (D := A - B) hN hNmax hc
      (by
        change _ ≤ B + (A - B); rwa [hoff])
  change _ < splineTranslatedMass F (-13 / 2) 50 e + Real.exp (-e / 2) * (A - B) at hr
  refine hr.trans_eq ?_
  rw [spline_translated_mass_eq hF, refined_appendix_mass_translation hc]
  simp only [hkernel]
  change Real.exp (-e / 2) * _ + _ = Real.exp (-e / 2) * (A + _)
  rw [hcorr]
  change Real.exp (-e / 2) * (B + _) + _ = _
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
