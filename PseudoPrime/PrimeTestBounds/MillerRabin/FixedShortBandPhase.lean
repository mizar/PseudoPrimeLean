/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBox

/-! # Rational phase bounds for a hundredth step -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Sine partial sum at a bracket endpoint divided by the mesh
denominator. Even and odd lengths provide opposite bounds. -/
def bandPhaseSum (n : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range n, (-1 : ℚ) ^ j * (x / 100) ^ (2 * j + 1) /
    (Nat.factorial (2 * j + 1) : ℚ)

private theorem phase_sum (n : ℕ) (x : ℚ) :
    (bandPhaseSum n x : ℝ) = bandSine n ((x : ℝ) / 100) := by
  simp only [bandPhaseSum, bandSine, Rat.cast_sum, Rat.cast_div, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]

/-- A positive root bracket inside the unit interval encloses the
sine at the mesh phase by two rational endpoint polynomials. -/
theorem band_phase_sum {l r : ℚ} {a : ℝ} (hl : 0 < l) (hr : r ≤ 1)
    (ha : a ∈ Set.Icc (l : ℝ) (r : ℝ)) :
    (bandPhaseSum 8 l : ℝ) ≤ Real.sin (a / 100) ∧
      Real.sin (a / 100) ≤ (bandPhaseSum 9 r : ℝ) := by
  have h0 : 0 < (l : ℝ) := by exact_mod_cast hl
  have h1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have hx := h0.trans_le (ha.1.trans ha.2)
  have hπ := Real.pi_gt_three
  rw [phase_sum, phase_sum]
  constructor
  · apply le_trans (Real.sum_lt_sin_of_pos (div_pos h0 (by norm_num only))
      (by decide : Even 8) (by decide)).le
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith only [hπ, h0]
    · linarith only [hπ, ha.2, h1]
    linarith only [ha.1]
  · apply le_trans _ (Real.sin_lt_sum_of_pos (div_pos hx (by norm_num only))
      (by decide : Odd 9)).le
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith only [hπ, h0, ha.1]
    · linarith only [hπ, h1]
    linarith only [ha.2]

end PseudoPrime.PrimeTestBounds.MillerRabin
