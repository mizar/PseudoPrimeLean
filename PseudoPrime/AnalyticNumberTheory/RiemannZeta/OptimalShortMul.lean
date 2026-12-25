/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortCenter
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpReadout
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortArithmetic
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpReadout
import all PseudoPrime.Analysis.IntegerPhase
import all PseudoPrime.Analysis.RoundedEulerProduct
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSeedPhase
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortCenter

/-! # Integer arithmetic for endpoint products -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Real and imaginary coordinates of the decoded integer pair. -/
private theorem short_coords (x : ℤ × ℤ) :
    (shortDecode x).re = (x.1 : ℝ) / 2 ^ 48 ∧ (shortDecode x).im = (x.2 : ℝ) / 2 ^ 48 := by
  simp only [shortDecode, Analysis.rationalComplexCast, Analysis.gridPair, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_natCast]
  simp only [Nat.cast_pow, Nat.cast_ofNat, and_self]

/-- One rounded coordinate has error at most half a binary unit. -/
private theorem short_half (x : ℤ) :
    |(Analysis.chirpRound x (2 ^ 47) : ℝ) / 2 ^ 48 - (x : ℝ) / 2 ^ 96| ≤ 1 / 2 ^ 49 := by
  have h := round_residual x (2 ^ 47) (by decide)
  rw [Int.cast_pow, Int.cast_ofNat] at h
  rw [show
      (Analysis.chirpRound x (2 ^ 47) : ℝ) / 2 ^ 48 - (x : ℝ) / 2 ^ 96 =
        ((Analysis.chirpRound x (2 ^ 47) : ℝ) * (2 * 2 ^ 47) - x) / 2 ^ 96
      by ring,
    abs_div, abs_of_pos (by norm_num only : (0 : ℝ) < 2 ^ 96)]
  exact
    (div_le_div_of_nonneg_right h (by norm_num only : (0 : ℝ) ≤ 2 ^ 96)).trans (by norm_num only)

/-- Two half-unit coordinate residuals give a single unit in complex norm.
This applies to the seed, composite, correction and final products. -/
theorem short_mul_error (x y : ℤ × ℤ) :
    ‖shortDecode (shortMul x y) - shortDecode x * shortDecode y‖ ≤ 1 / 2 ^ 48 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, (short_coords _).1,
    (short_coords (shortMul x y)).2, (short_coords x).1, (short_coords x).2, (short_coords y).1,
    (short_coords y).2]
  have h₁ := short_half (x.1 * y.1 - x.2 * y.2)
  have h₂ := short_half (x.1 * y.2 + x.2 * y.1)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_add] at h₁ h₂
  unfold shortMul
  dsimp only
  ring_nf at h₁ h₂ ⊢
  linarith only [h₁, h₂]

/-- The binary pair representing one decodes exactly. -/
theorem short_one : shortDecode (2 ^ 48, 0) = 1 := by
  apply Complex.ext
  · rw [(short_coords _).1, Complex.one_re]
    norm_num only [Int.cast_pow, Int.cast_ofNat]
  · rw [(short_coords _).2, Complex.one_im, Int.cast_zero, zero_div]

/-- Decoding preserves integer addition, so sums carry no rounding cost. -/
private noncomputable def shortAdd : (ℤ × ℤ) →+ ℂ where
  toFun := shortDecode
  map_zero' := by
    apply Complex.ext
    · rw [(short_coords _).1, Complex.zero_re, Prod.fst_zero, Int.cast_zero, zero_div]
    · rw [(short_coords _).2, Complex.zero_im, Prod.snd_zero, Int.cast_zero, zero_div]
  map_add' x y := by
    apply Complex.ext
    · rw [(short_coords _).1, Complex.add_re, (short_coords x).1, (short_coords y).1, Prod.fst_add,
        Int.cast_add, add_div]
    · rw [(short_coords _).2, Complex.add_im, (short_coords x).2, (short_coords y).2, Prod.snd_add,
        Int.cast_add, add_div]

/-- Either a pole plus weighted terms or a final product plus powers
may be summed entirely at the integer scale. -/
theorem short_add_sum (x : ℤ × ℤ) (f : ℕ → ℤ × ℤ) (s : Finset ℕ) :
    shortDecode (x + ∑ j ∈ s, f j) = shortDecode x + ∑ j ∈ s, shortDecode (f j) := by
  change shortAdd (x + ∑ j ∈ s, f j) = shortAdd x + ∑ j ∈ s, shortAdd (f j)
  rw [map_add, map_sum]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
