/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSquare
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-! # Uniform sine approximations on the centered staircase -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The sine polynomial with n terms for the staircase endpoints.
Even truncation lengths give lower bounds on the positive half-line. -/
noncomputable def bandSine (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)

/-- A common truncation error for all endpoints between zero and 8.
Compare consecutive even and odd sine polynomials. -/
theorem band_sine_error {n : ℕ} (hn : Even n) (hn' : n ≠ 0) {x : ℝ}
    (hl : 0 ≤ x) (hh : x ≤ 8) :
    |Real.sin x - bandSine n x| ≤ 8 ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ) := by
  rcases hl.eq_or_lt with h | h
  · subst x
    simp only [Real.sin_zero, bandSine, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div,
      Finset.sum_const_zero, sub_zero, abs_zero]
    positivity
  have ha : bandSine n x < Real.sin x := Real.sum_lt_sin_of_pos h hn hn'
  have hb := Real.sin_lt_sum_of_pos h hn.add_one
  rw [Finset.sum_range_succ, hn.neg_one_pow, one_mul] at hb
  rw [abs_of_pos (sub_pos.mpr ha)]
  exact (sub_lt_iff_lt_add'.mpr hb).le.trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hl hh _) (Nat.cast_nonneg _))

/-- Twice the weighted sum of endpoint differences. For sine it
equals the centered staircase transform multiplied by the frequency. -/
noncomputable def bandDifferences (z : ℕ → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 800, 2 * z (800 + i) *
    (φ (((i : ℝ) + 1) * (t / 100)) - φ (i * (t / 100)))

/-- Integrate the cosine on each cell by differentiating sine.
The identity holds even at zero since no frequency division occurs. -/
theorem band_sine_eq (z : ℕ → ℝ) (t : ℝ) :
    bandCosine z t * t = bandDifferences z Real.sin t := by
  rw [bandCosine, Finset.sum_mul, bandDifferences]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, ← intervalIntegral.integral_mul_const]
  apply congrArg (fun x ↦ 2 * z (800 + i) * x)
  have hc : Continuous (fun x : ℝ ↦ Real.cos (x * t) * t) :=
    (Real.continuous_cos.comp (continuous_id.mul_const t)).mul_const t
  have hd (x : ℝ) : HasDerivAt (fun y ↦ Real.sin (y * t)) (Real.cos (x * t) * t) x := by
    simpa only [one_mul] using ((hasDerivAt_id' x).mul_const t).sin
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (hc.intervalIntegrable _ _)]
  rw [show ((i : ℝ) / 100 + 1 / 100) * t = (i + 1) * (t / 100) by ring,
    show (i : ℝ) / 100 * t = i * (t / 100) by ring]

end PseudoPrime.PrimeTestBounds.MillerRabin
