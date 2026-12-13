/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-! # Monotonicity and interval bounds for geometric ratios -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The geometric positive-power ratio is increasing below one.
Clear the two positive denominators and cancel the common product.
This transfers certified node intervals to exact prime Euler costs. -/
theorem gamma_geometric_ratio_mono {r s : ℝ} (hrs : r ≤ s) (hs : s < 1) :
    r / (1 - r) ≤ s / (1 - s) := by
  apply (div_le_div_iff₀ (sub_pos.mpr (hrs.trans_lt hs)) (sub_pos.mpr hs)).mpr
  nlinarith only [hrs]

/-- A rational interval enclosing a node and ending below one encloses
its geometric ratio. Cast the endpoints and apply monotonicity twice.
This is the scalar interface used by the signed list combination. -/
theorem gamma_geometric_ratio_interval {l u : ℚ} {v : ℝ} (hl : (l : ℝ) ≤ v) (hu : v ≤ (u : ℝ))
    (hu1 : u < 1) :
    ((l / (1 - l) : ℚ) : ℝ) ≤ v / (1 - v) ∧ v / (1 - v) ≤ ((u / (1 - u) : ℚ) : ℝ) := by
  have huR : (u : ℝ) < 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hu1
    simpa only [Rat.cast_one] using h
  constructor
  · simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_one] using
      gamma_geometric_ratio_mono hl (hu.trans_lt huR)
  · simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_one] using gamma_geometric_ratio_mono hu huR

end PseudoPrime.Analysis
