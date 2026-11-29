/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Logarithmic bounds for exponential tails

A logarithmic lower bound on the argument replaces an exponential tail
by a power of the original parameter.
-/

namespace PseudoPrime.Analysis

/-- The function `x * exp (-x)` is nonincreasing for `x ≥ 1`.
For `x ≤ y`, use `1 + (y - x) ≤ exp (y - x)` and cancel the exponential. -/
public theorem antitoneOn_mul_exp_neg : AntitoneOn (fun x : ℝ ↦ x * Real.exp (-x)) (Set.Ici 1) := by
  intro x hx y _ hxy
  have hx' : 1 ≤ x := hx
  have hgap := mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hxy)
  have hscale := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - x)) (zero_le_one.trans hx')
  have h : y ≤ x * Real.exp (y - x) := by nlinarith only [hgap, hscale]
  calc
    y * Real.exp (-y) ≤ (x * Real.exp (y - x)) * Real.exp (-y) :=
      mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _ = x * Real.exp (-x) := by rw [mul_assoc, ← Real.exp_add, show y - x + -y = -x by ring]

/-- If `u ≥ k * log q ≥ 1` for `q > 0`, multiplying the exponential tail
by `q ^ 2` gives the power bound `(k * log q) * q ^ (2 - k)`. -/
public theorem sq_mul_exp_tail_le_rpow {q k u : ℝ} (hq : 0 < q) (hk : 1 ≤ k * Real.log q)
    (hu : k * Real.log q ≤ u) :
    q ^ 2 * (u * Real.exp (-u)) ≤ (k * Real.log q) * q ^ ((2 : ℝ) - k) := by
  have h :=
    antitoneOn_mul_exp_neg (show k * Real.log q ∈ Set.Ici 1 from hk)
      (show u ∈ Set.Ici 1 from hk.trans hu) hu
  calc
    _ ≤ q ^ 2 * ((k * Real.log q) * Real.exp (-(k * Real.log q))) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg q)
    _ = _ := by
      have hq2 : q ^ 2 = Real.exp (Real.log q * 2) := by
        simpa only [Nat.cast_ofNat, mul_comm (2 : ℝ), Real.exp_log hq] using
          (Real.exp_natCast_mul 2 (Real.log q)).symm
      rw [hq2, Real.rpow_def_of_pos hq, mul_left_comm, ← Real.exp_add]
      congr 2
      ring

/-- When `L ≥ 16 * R * (log q)^2` and `R > 0`, the square-root argument
`sqrt (L / R)` yields the bound `4 * log q / q²` for the split error term.
The hypothesis `4 * log q ≥ 1` puts the argument in the decreasing range. -/
public theorem sqrt_exp_tail_le_log_div_sq {L R q : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hk : 1 ≤ 4 * Real.log q) (hL : 16 * R * Real.log q ^ 2 ≤ L) :
    q * (q - 1) * (Real.sqrt (L / R) * Real.exp (-Real.sqrt (L / R))) ≤ 4 * Real.log q / q ^ 2 := by
  have hsq : (4 * Real.log q) ^ 2 ≤ L / R := by
    apply (le_div_iff₀ hR).mpr
    calc
      _ = 16 * R * Real.log q ^ 2 := by ring
      _ ≤ _ := hL
  have hu : 4 * Real.log q ≤ Real.sqrt (L / R) := Real.le_sqrt_of_sq_le hsq
  have h := sq_mul_exp_tail_le_rpow hq hk hu
  have hpower : q ^ ((2 : ℝ) - 4) = (q ^ 2)⁻¹ := by
    rw [show (2 : ℝ) - 4 = -(2 : ℝ) by norm_num only, Real.rpow_neg hq.le]
    simp only [Real.rpow_ofNat]
  rw [hpower, ← div_eq_mul_inv] at h
  have hqmul : q * (q - 1) ≤ q ^ 2 := by nlinarith only [hq.le]
  exact
    (mul_le_mul_of_nonneg_right hqmul (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))).trans h

end PseudoPrime.Analysis
