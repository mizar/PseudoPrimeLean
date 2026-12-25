/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortStore
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortPowers
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortFactors
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotatedTable

/-! # Size bounds for the two endpoint tables -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Select the stored amplitude for the right or left endpoint. -/
def shortSide (right : Bool) : ℕ → ℤ × ℤ :=
  if right then shortTurn else shortLeft

/-- Both endpoint amplitudes use the same scale and differ only in the sign of the angle. -/
private theorem side_error (right : Bool) {n : ℕ} (hn : 0 < n) (hu : n ≤ 1600) :
    ‖shortDecode (shortSide right n) -
          (n : ℂ) ^
            (-(↑(1 / 2 : ℝ) +
                ↑(if right then (1 / 1000000 : ℝ) else -(1 / 1000000 : ℝ)) * Complex.I))‖ ≤
      1 / 2 ^ 48 := by
  cases right
  · exact short_left_error hn hu
  · exact short_turn_error hn hu

/-- The real part of the endpoint exponent is one half for either choice of offset. -/
private theorem side_re (t : ℝ) : (↑(1 / 2 : ℝ) + ↑t * Complex.I).re = 1 / 2 := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, add_zero]

/-- Amplitudes fit in a single digit by comparison with a power of norm at most one. -/
theorem short_side_fits (right : Bool) {n : ℕ} (hn : 0 < n) (hu : n ≤ 1600) :
    ShortFits 1 (shortSide right n) := by
  have he := (norm_sub_norm_le _ _).trans (side_error right hn hu)
  apply short_fits_norm
  have hp := short_norm_le (side_re (if right then (1 / 1000000 : ℝ) else -(1 / 1000000))) hn
  linarith only [he, hp]

/-- The rounded center fits in one field by the exponential approximation bound. -/
theorem short_center_fits {m n : ℕ} (hm : (m : ℝ) / 10 ^ 9 ≤ 6000) (hn : 0 < n) (hu : n ≤ 1600) :
    ShortFits 1 (shortCenter (shortIndex m (shortLog n).1)) := by
  have he := short_phase_bound (short_index_error hn hu hm).1 (short_center_close _)
  rw [mul_comm Complex.I, ← Complex.ofReal_ratCast, norm_sub_rev] at he
  have hp := (norm_sub_norm_le _ _).trans he
  rw [Complex.norm_exp_ofReal_mul_I] at hp
  exact short_fits_norm (by linarith only [hp])

/-- Every rounded power fits by the uniform factor error for the corresponding endpoint. -/
theorem short_power_fits {m : ℕ} (hm : (m : ℝ) / 10 ^ 9 ≤ 6000) (right : Bool) (n : ℕ) (hn : 0 < n)
    (hu : n ≤ 1600) : ShortFits 1 (shortPowers m (shortSide right) n) := by
  have ht :=
    short_powers_table m (N := 1600) le_rfl (shortSide right) (fun _ h u => side_error right h u)
  exact
    short_factor_fits (side_re _) (short_table_factors (rotated_table_sound rfl hm le_rfl ht)) hn hu

/-- A split uses two previously computed powers, since the divisor is unsplit. -/
theorem short_split_power (m : ℕ) (r : ℕ → ℤ × ℤ) {n : ℕ} (hu : n ≤ 1600)
    (h : shortSplit n = true) :
    shortPowers m r n =
      shortMul (shortPowers m r (shortDivisor n)) (shortPowers m r (n / shortDivisor n)) := by
  have ht := short_split_lt (show n < 2 ^ (10 + 1) from hu.trans_lt (by decide)) h
  have hd := h
  simp only [shortSplit, decide_eq_true_eq] at hd
  have hs : shortSplit (shortDivisor n) ≠ true := by
    intro ha
    simp only [shortSplit, decide_eq_true_eq] at ha
    exact (Nat.ne_of_lt ha.2.1) hd.2.2.2
  conv_lhs => rw [shortPowers, shortBuild, ite_eq_left h]
  rw [short_build_stable m r ht]
  conv_rhs => rw [shortPowers, shortBuild, ite_eq_right hs]
  rfl

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
