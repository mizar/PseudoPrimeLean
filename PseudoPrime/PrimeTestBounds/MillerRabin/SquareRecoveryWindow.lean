/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import Mathlib.Analysis.Complex.ExponentialBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply2657
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareRecoveryAbelCore

/-! # The low Chebyshev window for square recovery -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The upper endpoint of the square recovery window stays within the certified
psi range for every radius in [465/2, 280], so the Abel lower bound applies
to any decreasing smooth weight vanishing there. -/
theorem square_window_abel_lower_280 {r : ℝ} (hr : 465 / 2 ≤ r) (hr' : r ≤ 280) {f : ℝ → ℝ} (V : ℝ)
    (hV : V = Real.exp (21 / 16) * r) (hf : ∀ t ∈ Set.Icc r V, DifferentiableAt ℝ f t)
    (hd : ContinuousOn (deriv f) (Set.Icc r V)) (hn : ∀ t ∈ Set.Icc r V, deriv f t ≤ 0)
    (hfr : 0 ≤ f r) (hend : f V = 0) :
    -(f r * (r + 81 / 100 * Real.sqrt r)) -
        (∫ t in r..V, deriv f t * (t - 81 / 100 * Real.sqrt t)) ≤
      ∑ k ∈ Finset.Ioc ⌊r⌋₊ ⌊V⌋₊, f k * ArithmeticFunction.vonMangoldt k := by
  have h0 : 0 ≤ r := le_trans (by norm_num only : (0 : ℝ) ≤ 465 / 2) hr
  have he : Real.exp (21 / 16) ≤ 9 := by
    have ht := Real.exp_le_exp.mpr (by norm_num only : (21 / 16 : ℝ) ≤ 1 + 1)
    rw [Real.exp_add] at ht
    exact
      ht.trans (by nlinarith only [mul_self_lt_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three])
  have hlo : r ≤ V := hV ▸ le_mul_of_one_le_left h0 (Real.one_le_exp (by norm_num only))
  have hhi : V < 2657 := by
    rw [hV]
    linarith only [mul_le_mul_of_nonneg_right he h0, hr']
  exact
    square_recovery_abel_core h0 hlo
      (fun _ ht ↦ psi81_abs_before2657 (by linarith only [hr, ht.1]) (ht.2.trans_lt hhi)) hf hd hn
      hfr hend

/-- The radius-278 specialization of `square_window_abel_lower_280`. -/
theorem square_window_abel_lower {r : ℝ} (hr : 465 / 2 ≤ r) (hr' : r ≤ 278) {f : ℝ → ℝ} (V : ℝ)
    (hV : V = Real.exp (21 / 16) * r) (hf : ∀ t ∈ Set.Icc r V, DifferentiableAt ℝ f t)
    (hd : ContinuousOn (deriv f) (Set.Icc r V)) (hn : ∀ t ∈ Set.Icc r V, deriv f t ≤ 0)
    (hfr : 0 ≤ f r) (hend : f V = 0) :
    -(f r * (r + 81 / 100 * Real.sqrt r)) -
        (∫ t in r..V, deriv f t * (t - 81 / 100 * Real.sqrt t)) ≤
      ∑ k ∈ Finset.Ioc ⌊r⌋₊ ⌊V⌋₊, f k * ArithmeticFunction.vonMangoldt k :=
  square_window_abel_lower_280 hr (hr'.trans (by norm_num only)) V hV hf hd hn hfr hend

end PseudoPrime.PrimeTestBounds.MillerRabin
