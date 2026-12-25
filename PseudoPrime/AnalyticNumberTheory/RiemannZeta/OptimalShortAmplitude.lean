/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotatedTable
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortInputs
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortMul
import all PseudoPrime.Analysis.IntegerPhase
import all PseudoPrime.Analysis.RoundedEulerProduct

/-! # Scaled reciprocal square roots and rounded complex amplitudes -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Fixed-point lower approximation of the reciprocal square root.
The square root is evaluated once for each distinct base. -/
@[expose]
def shortRoot (p : ℕ) : ℕ :=
  Nat.sqrt (10 ^ 42 / p)

/-- Squaring eliminates the real square root from the comparison of
the integer lower and upper ticks. -/
private theorem root_bracket {p : ℕ} (hp : 0 < p) :
    (shortRoot p : ℝ) * Real.sqrt p ≤ 10 ^ 21 ∧
      10 ^ 21 ≤ ((shortRoot p : ℝ) + 1) * Real.sqrt p := by
  have h₁ : shortRoot p ^ 2 * p ≤ 10 ^ 42 := by
    rw [sq, ← Nat.le_div_iff_mul_le hp, ← Nat.le_sqrt]
    exact le_rfl
  have h₂ : 10 ^ 42 < (shortRoot p + 1) ^ 2 * p := by
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_sqrt' _)
  have hx : 0 ≤ (shortRoot p : ℝ) := Nat.cast_nonneg _
  have hy : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ (mul_nonneg hx hy) (by norm_num only), mul_pow, Real.sq_sqrt (Nat.cast_nonneg p),
    ← pow_mul]
  rw [← sq_le_sq₀ (by norm_num only) (mul_nonneg (add_nonneg hx zero_le_one) hy), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg p), ← pow_mul]
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂.le⟩

/-- The exact positive root and the rounded root differ by at most
one decimal tick. Division by the root is safe for every positive base. -/
theorem short_root_error {p : ℕ} (hp : 0 < p) :
    |(shortRoot p : ℝ) / 10 ^ 21 - (Real.sqrt p)⁻¹| ≤ 1 / 10 ^ 21 := by
  have ht := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp : (0 : ℝ) < p)
  obtain ⟨hl, hu⟩ := root_bracket hp
  have hh := (le_div_iff₀ ht).mpr hl
  have hg := (div_le_iff₀ ht).mpr hu
  rw [div_eq_mul_inv] at hh hg
  rw [abs_le]
  constructor <;> linarith only [hh, hg]

/-- The Euclidean norm of two half-unit residuals is below three
quarters of a unit, leaving room for the analytic input errors. -/
private theorem short_round_norm {z : ℂ} (hr : |z.re| ≤ 1 / 2 ^ 49) (hi : |z.im| ≤ 1 / 2 ^ 49) :
    ‖z‖ ≤ 3 / (4 * 2 ^ 48) := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h₁ h₂
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num only), Complex.sq_norm, Complex.normSq_apply]
  rw [← sq, ← sq]
  exact (add_le_add h₁ h₂).trans (by norm_num only)

/-- Multiply the decimal root tick by the decimal phase and round
directly to 48 fractional bits without intermediate rounding. -/
@[expose]
def shortAmplitude (p : ℕ) (q : ℤ × ℤ) : ℤ × ℤ :=
  (shortFraction (shortRoot p * q.1) (10 ^ 42), shortFraction (shortRoot p * q.2) (10 ^ 42))

/-- Both decimal factors have scale 10^21, so the product uses scale
10^42. Coordinate bounds give the sharper Euclidean rounding estimate. -/
theorem short_amplitude_error (p : ℕ) (q : ℤ × ℤ) :
    ‖shortDecode (shortAmplitude p q) -
          Complex.ofReal (shortRoot p / 10 ^ 21) *
            Analysis.rationalComplexCast (Analysis.gridPair (10 ^ 21) q)‖ ≤
      3 / (4 * 2 ^ 48) := by
  have h (a : ℤ) := short_fraction_error (shortRoot p * a) (by decide : (0 : ℤ) < 10 ^ 42)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] at h
  apply short_round_norm
  · rw [Complex.sub_re, (short_coords _).1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    simp only [shortAmplitude, Analysis.rationalComplexCast, Analysis.gridPair, Rat.cast_div,
      Rat.cast_intCast, Rat.cast_natCast]
    simp only [Nat.cast_pow, Nat.cast_ofNat, div_mul_div_comm, ← pow_add]
    exact h q.1
  · rw [Complex.sub_im, (short_coords _).2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    simp only [shortAmplitude, Analysis.rationalComplexCast, Analysis.gridPair, Rat.cast_div,
      Rat.cast_intCast, Rat.cast_natCast]
    simp only [Nat.cast_pow, Nat.cast_ofNat, div_mul_div_comm, ← pow_add]
    exact h q.2

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
