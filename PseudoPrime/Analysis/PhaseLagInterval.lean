/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A bounded interval for the logarithmic base -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For u ≥ 2 and k positive, u^k ≥ ku. Bernoulli's inequality
for k−1 applied at 1 gives the prefactor k for the final power. -/
private theorem multiple_le_pow {u : ℝ} (hu : 2 ≤ u) {k : ℕ} (hk : 0 < k) :
    (k : ℝ) * u ≤ u ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have ha := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num only) n
  have hb :=
    pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 + 1 by norm_num only) (show 1 + 1 ≤ u by linarith only [hu])
      n
  rw [pow_succ, Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right (by linarith only [ha, hb]) (by linarith only [hu])

/-- If 1 ≤ k and 32k ≤ W, then W ≤ (W/k)^k. This will put
the chosen zero height below the square root of the resulting base. -/
theorem phase_scale_le_power {W : ℝ} {k : ℕ} (hk : 0 < k) (hs : 32 * (k : ℝ) ≤ W) :
    W ≤ (W / k) ^ k := by
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hu : 2 ≤ W / k := (le_div_iff₀ hp).mpr (by linarith only [hs, hp])
  exact (mul_div_cancel₀ W hp.ne').symm.le.trans (multiple_le_pow hu hk)

/-- For B ≥ 3 the radius-one neighborhoods of the multiples
d(B+1), 1 ≤ d ≤ 2B, are all in [B,3B²]. Multiply by the positive
step and use (B−3)B ≥ 0 at the upper endpoint. -/
theorem phase_lag_mem {B r z : ℝ} (hb : 3 ≤ B) (hr : r ≤ 1) {d : ℕ} (hd : 1 ≤ d)
    (hdb : (d : ℝ) ≤ 2 * B) (hz : z ∈ Set.Icc (d * (B + 1) - r) (d * (B + 1) + r)) :
    z ∈ Set.Icc B (3 * B ^ 2) := by
  have hp : 0 ≤ B + 1 := by linarith only [hb]
  have hd' : (1 : ℝ) ≤ d := (Nat.cast_one.symm.le.trans (Nat.cast_le.mpr hd))
  constructor
  · linarith only [hz.1, hr, mul_le_mul_of_nonneg_right hd' hp]
  linarith only [hz.2, hr, hb, mul_le_mul_of_nonneg_right hdb hp,
    mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ B by linarith only [hb])]

end PseudoPrime.Analysis
