/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Choosing a power proportional to the zero count -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For W ≥ 300 there is a positive integer k between W/36 and
W/32. Take the floor at the upper endpoint, so even a single
power gives the required unbounded family of base intervals. -/
private theorem exists_phase_index {W : ℝ} (hw : 300 ≤ W) :
    ∃ k : ℕ, 0 < k ∧ 32 * (k : ℝ) ≤ W ∧ W ≤ 36 * (k : ℝ) := by
  have hu := Nat.floor_le (show 0 ≤ W / 32 by linarith only [hw])
  have hl := Nat.lt_floor_add_one (W / 32)
  exact
    ⟨⌊W / 32⌋₊, Nat.cast_pos.mp (by linarith only [hl, hw] : (0 : ℝ) < (⌊W / 32⌋₊ : ℝ)), by
      linarith only [hu], by linarith only [hl, hw]⟩

/-- The exponential at 4 is at least 36. Raise the standard
rational lower bound at 1 only to the fourth power. -/
private theorem phase_exp_four : 36 ≤ Real.exp 4 := by
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num only) he 4
  rw [← Real.exp_natCast_mul] at hp
  norm_num only [Nat.cast_ofNat, mul_one] at hp
  exact le_trans (by norm_num only) hp

/-- At W ≥ 300 choose a positive k ≤ W/32 with W ≤ 36k.
The search factor (W/k)^k is at most exp(W/8). This replaces
the discrete parameter by a uniform exponential scale. -/
theorem exists_phase_power_index {W : ℝ} (hw : 300 ≤ W) :
    ∃ k : ℕ, 0 < k ∧ 32 * (k : ℝ) ≤ W ∧ W ≤ 36 * (k : ℝ) ∧ (W / k) ^ k ≤ Real.exp (W / 8) := by
  obtain ⟨k, hk, hu, hl⟩ := exists_phase_index hw
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ht := ((div_le_iff₀ hp).mpr hl).trans phase_exp_four
  refine
    ⟨k, hk, hu, hl, (pow_le_pow_left₀ (div_nonneg (by linarith only [hw]) hp.le) ht k).trans ?_⟩
  rw [← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (by linarith only [hu])

end PseudoPrime.Analysis
