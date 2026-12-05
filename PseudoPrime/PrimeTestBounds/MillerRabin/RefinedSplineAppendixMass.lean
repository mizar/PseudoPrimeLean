/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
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
  cubicBernstein (splineLowerControl a) (splineLowerControl b)
    (splineLowerControl c) (splineLowerControl d) (10240 * (u + 13 / 2) - (j : ℝ)) /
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
  have hreal : (j : ℝ) + 1 < 66560 := by
    exact_mod_cast refined_gain_cell_lt_before_origin hj
  have hj' : j < 578560 :=
    (Nat.lt_succ_self j).trans ((refined_gain_cell_lt_before_origin hj).trans (by decide))
  have hselected : (128 : ℕ) = if j ∈ refinedGainCells.toFinset then 128 else 1 := by
    rw [ite_eq_left (List.mem_toFinset.mpr hj)]
  have hi' : (i : ℝ) + 1 ≤ 128 := by exact_mod_cast Nat.succ_le_of_lt hi
  have henv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      refinedAppendixUnshifted (lo + δ * t) =
        refinedSplineClipSubcell j ((i : ℝ) / 128) (((i : ℝ) + 1) / 128) t := by
    have hu : ((j : ℝ) + ((i : ℝ) + t) / 128) / 10240 - 13 / 2 + 0 < 0 :=
      by linarith only [ht.2, hi', hreal]
    have hh := refined_spline_clip_kernel_on_closed hj' hselected hi
      (s := ((i : ℝ) + t) / 128) (e := 0) (by linarith only [ht.1])
      (by linarith only [ht.2]) hu
    norm_num only [Nat.cast_ofNat, add_zero] at hh
    rw [show (128 : ℝ) * (((i : ℝ) + t) / 128) - i = t by ring] at hh
    simpa only [refinedAppendixUnshifted, harg] using hh
  have he : refinedSubcellIntegral j i = q * ∫ t in (0 : ℝ)..1, f (lo + δ * t) := by
    rcases hc : refinedSplineControls j with ⟨a, b, c, d⟩
    rw [refinedSubcellIntegral, hc, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
      simpa only [Set.uIcc_of_le zero_le_one] using ht
    dsimp only [f]
    rw [henv t ht', refinedSplineClipSubcell, refinedCoarseClipValue, hc, hs, harg]
    dsimp only [q]
    have hcoord : (1 - t) * ((i : ℝ) / 128) + t * (((i : ℝ) + 1) / 128) =
        ((i : ℝ) + t) / 128 := by ring
    simp only [hcoord]
    rw [show -( -13 / 2 + ((j : ℝ) + ((i : ℝ) + t) / 128) / 10240) / 2 =
      -(((j : ℝ) + ((i : ℝ) + t) / 128) / 10240 - 13 / 2) / 2 by ring]
    ring
  rw [he]
  dsimp only [δ, q]
  ring

/-- Sum the physical weighted gains over all 128 subdivisions of
each of the selected Appendix A cells. -/
noncomputable def refinedAppendixGain : ℝ :=
  (refinedGainCells.map fun j ↦ ((List.range 128).map fun i ↦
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

end PseudoPrime.PrimeTestBounds.MillerRabin
