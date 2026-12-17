/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaRows
import PseudoPrime.Analysis.FixedPointExponentialIntervals
public import Mathlib.Algebra.Order.Floor.Div

/-! # Fixed-point ratios for the shared gamma table -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- All gamma rows share this denominator. Each column is accumulated
as an integer before division by the scale. -/
def gammaScale : ℕ :=
  10 ^ 20

/-- Endpoints for one step of length 1/200, rounded outwards at the
shared scale. Four such steps move to the next rate. -/
def gammaUnit : ℕ × ℕ :=
  (99501247919268231335, 99501247919268231336)

/-- The lower and upper endpoints contain the scaled ratio x and the
upper endpoint is at most the scale. This invariant controls subtraction. -/
def GammaRatio (p : ℕ × ℕ) (x : ℝ) : Prop :=
  p.2 ≤ gammaScale ∧ x * gammaScale ∈ Set.Icc (p.1 : ℝ) (p.2 : ℝ)

/-- Multiplication of nonnegative intervals at the shared scale.
Round the lower product down and the upper product up. -/
def gammaMul (p q : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 * q.1 / gammaScale, (p.2 * q.2) ⌈/⌉ gammaScale)

/-- Ceiling division at a positive denominator gives the required upper
cross-product inequality for both ratio and coefficient updates. -/
theorem gamma_ceil_mul (x : ℕ) {d : ℕ} (hd : 0 < d) : x ≤ (x ⌈/⌉ d) * d := by
  rw [mul_comm]
  exact (ceilDiv_le_iff_le_mul hd).mp le_rfl

/-- A Taylor interval computed at ten extra decimal places certifies both
endpoints of the unit step after rescaling. -/
theorem gamma_unit_valid : GammaRatio gammaUnit (Real.exp (-1 / 200)) := by
  have hl :=
    Analysis.expNegFixedLower_le 1 200 (10 ^ 30) 14 (by decide) (by decide)
      (by norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat])
  have hu := Analysis.expNegFixedUpper_ge 1 200 (10 ^ 30) 14 (by decide) (by decide)
  have h₁ : 99501247919268231335 * 10 ^ 10 ≤ Analysis.expNegFixedLower 1 200 (10 ^ 30) 14 := by
    decide +kernel
  have h₂ : Analysis.expNegFixedUpper 1 200 (10 ^ 30) 14 ≤ 99501247919268231336 * 10 ^ 10 := by
    decide +kernel
  have h₃ := (Nat.cast_le (α := ℝ) |>.mpr h₁).trans hl
  have h₄ := hu.trans (Nat.cast_le (α := ℝ) |>.mpr h₂)
  refine ⟨by decide, ?_, ?_⟩ <;>
    norm_num only [gammaScale, gammaUnit, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat] at h₃ h₄ ⊢
  · linarith only [h₃]
  · linarith only [h₄]

/-- Multiplication preserves both the enclosure and the scale cap.
Cancel one scale factor after comparing the two integer products. -/
theorem GammaRatio.mul {p q : ℕ × ℕ} {x y : ℝ} (hp : GammaRatio p x) (hq : GammaRatio q y) :
    GammaRatio (gammaMul p q) (x * y) := by
  have hs : 0 < gammaScale := by decide
  have hr : (0 : ℝ) < gammaScale := Nat.cast_pos.mpr hs
  have hx := (Nat.cast_nonneg _).trans hp.2.1
  have hy := (Nat.cast_nonneg _).trans hq.2.1
  refine ⟨(ceilDiv_le_iff_le_mul hs).mpr (Nat.mul_le_mul hp.1 hq.1), ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hr
    rw [show x * y * gammaScale * gammaScale = x * gammaScale * (y * gammaScale) by ring]
    refine le_trans ?_ (mul_le_mul hp.2.1 hq.2.1 (Nat.cast_nonneg _) hx)
    exact_mod_cast Nat.div_mul_le_self (p.1 * q.1) gammaScale
  · apply le_of_mul_le_mul_right _ hr
    rw [show x * y * gammaScale * gammaScale = x * gammaScale * (y * gammaScale) by ring]
    refine le_trans (mul_le_mul hp.2.2 hq.2.2 hy (Nat.cast_nonneg _)) ?_
    exact_mod_cast gamma_ceil_mul (p.2 * q.2) hs

/-- Starting with the unit interval, advance four rounded steps per row.
The value at j encloses the ratio for rate index j. -/
def gammaRatioAt : ℕ → ℕ × ℕ
  | 0 => gammaUnit
  | j + 1 =>
    let p := gammaRatioAt j
    gammaMul (gammaMul (gammaMul (gammaMul p gammaUnit) gammaUnit) gammaUnit) gammaUnit

/-- The actual ratio is exp(-(4j+1)/200). The induction uses the
exponential addition law once for each rounded update. -/
theorem gamma_ratio_valid (j : ℕ) :
    GammaRatio (gammaRatioAt j) (Real.exp (-(4 * (j : ℝ) + 1) / 200)) := by
  induction j with
  | zero => simpa only [gammaRatioAt, Nat.cast_zero, mul_zero, zero_add] using gamma_unit_valid
  | succ j
    ih =>
    have h :=
      (((ih.mul gamma_unit_valid).mul gamma_unit_valid).mul gamma_unit_valid).mul gamma_unit_valid
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at h
    rw [gammaRatioAt, Nat.cast_succ,
      show
        -(4 * ((j : ℝ) + 1) + 1) / 200 =
          -(4 * (j : ℝ) + 1) / 200 + -1 / 200 + -1 / 200 + -1 / 200 + -1 / 200
        by ring]
    exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
