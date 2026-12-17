/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandShift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPolynomial

/-! # The exact series of the centered staircase -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational coefficient of the centered cosine transform in powers
of the squared frequency. Scale the transform by 10^11 to keep
the normalized coefficients near one. -/
def bandCoefficient (z : ℕ → ℤ) (j : ℕ) : ℚ :=
  let k := 2 * j + 1
  2 * (-1 : ℚ) ^ j * bandPower z k 800 / 100 ^ k / Nat.factorial k / 10 ^ 11

/-- Real coefficients of the power series used in the root expansion. -/
noncomputable def bandCoeffs (z : ℕ → ℤ) (j : ℕ) : ℝ :=
  bandCoefficient z j

private theorem sine_series (z : ℕ → ℤ) (t : ℝ) :
    HasSum (fun j : ℕ ↦ bandCoeffs z j * (t ^ 2) ^ j * t * 10 ^ 11)
      (bandDifferences (fun i ↦ (z i : ℝ)) Real.sin t) := by
  have h :=
    hasSum_sum (s := Finset.range 800)
      (fun i _ ↦
        ((Real.hasSum_sin (((i : ℝ) + 1) * (t / 100))).sub
              (Real.hasSum_sin (i * (t / 100)))).mul_left
          (2 * (z (800 + i) : ℝ)))
  refine h.congr_fun ?_
  intro j
  dsimp only [bandCoeffs, bandCoefficient]
  push_cast
  rw [band_power_cast, Finset.mul_sum, Finset.sum_div, Finset.sum_div, Finset.sum_div,
    Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_pow, div_pow, pow_add, pow_mul]
  ring

private theorem cosine_zero (z : ℕ → ℤ) :
    bandCosine (fun i ↦ (z i : ℝ)) 0 = bandCoeffs z 0 * 10 ^ 11 := by
  dsimp only [bandCoeffs, bandCoefficient]
  rw [bandCosine, show 2 * 0 + 1 = (1 : ℕ) by decide, Nat.factorial_one]
  push_cast
  rw [band_power_cast, Finset.mul_sum, Finset.sum_div, Finset.sum_div, Finset.sum_div,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_zero, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The odd sine series gives a series in t² after removing t.
At zero use the exact constant cell integral instead of division. -/
theorem band_series_cosine (z : ℕ → ℤ) (t : ℝ) :
    bandCosine (fun i ↦ (z i : ℝ)) t = bandSeries (bandCoeffs z) 0 (t ^ 2) * 10 ^ 11 := by
  by_cases ht : t = 0
  · subst t
    rw [cosine_zero, bandSeries, zero_pow (by decide : 2 ≠ 0),
      tsum_eq_single 0 (fun j hj ↦ by rw [zero_pow hj, mul_zero]), zero_add, pow_zero, mul_one]
  have h := (sine_series z t).tsum_eq
  rw [tsum_mul_right, tsum_mul_right, ← band_sine_eq] at h
  apply mul_right_cancel₀ ht
  simp only [bandSeries, Nat.add_zero]
  rw [← h, mul_right_comm]

end PseudoPrime.PrimeTestBounds.MillerRabin
