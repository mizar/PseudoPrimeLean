/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ExponentialRampLocalSeries

/-! # Local ramp corrections and logarithmic cutoff counts -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- At a positive power with local value zero, the actual signed ramp
correction is at most one copy of the ramp weight. The inequality W<=exp(-u)
proves this for every real u. This is the sharper ramified local comparison. -/
theorem exponentialRampLocalCorrection_zero_le_weight (u : ℝ) {k : ℕ} (hk : 0 < k) :
    exponentialRampLocalCorrection 0 u k ≤ exponentialRampWeight u := by
  simp only [exponentialRampLocalCorrection, zero_pow hk.ne', add_zero, Complex.one_re, one_mul]
  linarith only [(exponentialRampWeight_bounds u).2]

/-- Number of positive powers retained by the actual ramp cutoff at scale x.
The cutoff is (99/40)x. This natural-floor count gives a uniform bound for
ramified primes and, with one extra unit, for the minus-one local value. -/
noncomputable def gammaRampPowerCount (p : ℕ) (x : ℝ) : ℝ :=
  (⌊Real.log ((99 / 40 : ℝ) * x) / Real.log p⌋₊ : ℝ)

/-- The actual normalized ramified ramp series is bounded by its cutoff count
divided by sqrt x for p>1 and x>0. Specialize the proved signed local series
bound at zero before dividing by the nonnegative scale factor. -/
theorem gamma_ramp_zero_series_le_count {p : ℕ} (hp : 1 < p) {x : ℝ} (hx : 0 < x) :
    (∑' k : ℕ, exponentialRampLocalCorrection 0 ((p : ℝ) ^ (k + 1) / x) (k + 1)) / Real.sqrt x ≤
      gammaRampPowerCount p x / Real.sqrt x := by
  have h := exponentialRamp_prime_power_correction_le_count (c := (0 : ℂ)) (Or.inl rfl) hp hx
  norm_num only at h
  simp only [ite_false, add_zero] at h
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg x)

/-- For local value minus one, the actual normalized signed ramp series is
bounded by the cutoff count plus one, divided by sqrt x. The existing parity
count retains nonpositive even powers and the cutoff tail. This supplies the
ramp part to combine with twice the odd Euler cost. -/
theorem gamma_ramp_neg_one_series_le_count {p : ℕ} (hp : 1 < p) {x : ℝ} (hx : 0 < x) :
    (∑' k : ℕ, exponentialRampLocalCorrection (-1) ((p : ℝ) ^ (k + 1) / x) (k + 1)) / Real.sqrt x ≤
      (gammaRampPowerCount p x + 1) / Real.sqrt x := by
  have h :=
    exponentialRamp_prime_power_correction_le_count (c := (-1 : ℂ)) (Or.inr (Or.inr rfl)) hp hx
  rw [ite_eq_left rfl] at h
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg x)

/-- For x at least one, the cutoff count is bounded by its real logarithmic
quotient. Positivity of both logarithms permits the natural-floor inequality.
This removes the discrete cutoff from quantitative scale estimates. -/
theorem gamma_ramp_count_le_log {p : ℕ} (hp : 1 < p) {x : ℝ} (hx : 1 ≤ x) :
    gammaRampPowerCount p x ≤ Real.log ((99 / 40 : ℝ) * x) / Real.log p := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hcut : (1 : ℝ) ≤ (99 / 40 : ℝ) * x := by nlinarith only [hx]
  exact Nat.floor_le (div_nonneg (Real.log_nonneg hcut) (Real.log_nonneg hpR.le))

end PseudoPrime.Analysis
