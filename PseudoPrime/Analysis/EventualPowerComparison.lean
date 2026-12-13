/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

/-! # Eventual bounds for real powers and their natural floors -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- If b<A, every fixed multiple C*x^b is eventually at most x^A.
Multiply the eventual lower bound for x^(A-b) by x^b. Used to absorb constants
and floor losses in the prime-count parameter selection. -/
theorem eventually_const_mul_rpow_le_rpow {b A C : ℝ} (h : b < A) :
    Filter.Eventually (fun x : ℝ ↦ C * x ^ b ≤ x ^ A) Filter.atTop := by
  have he := (tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop C
  filter_upwards [he, Filter.eventually_gt_atTop (0 : ℝ)] with x hx hp
  calc
    C * x ^ b ≤ x ^ (A - b) * x ^ b := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hp.le b)
    _ = x ^ A := by rw [← Real.rpow_add hp, sub_add_cancel]

/-- For 0<=b<A, x^b is eventually at most floor(x^A).
Use x^A>=2*x^b and x^b>=1 to absorb the unit floor error. This supplies a natural
cutoff below the desired real log-power bound. -/
theorem eventually_rpow_le_nat_floor_rpow {b A : ℝ} (hb : 0 ≤ b) (h : b < A) :
    Filter.Eventually (fun x : ℝ ↦ x ^ b ≤ (Nat.floor (x ^ A) : ℝ)) Filter.atTop := by
  filter_upwards [eventually_const_mul_rpow_le_rpow (C := 2) h,
    Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hb1 := Real.one_le_rpow hx1 hb
  have hf := Nat.lt_floor_add_one (x ^ A)
  nlinarith only [hx, hb1, hf]

end PseudoPrime.Analysis
