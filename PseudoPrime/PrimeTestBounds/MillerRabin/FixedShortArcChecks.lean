/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcGrid

/-! # Rational endpoint checks for moving intervals -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm bounds enclosing exp(t/2) certify both the
endpoint primitive and the full cutoff at t by squaring the upper bound. -/
theorem arc_exp {t l h : ℚ} (j : ℕ) (hl : 0 < l) (hh : 0 < h)
    (h1 : Analysis.rationalLogIntervalCheck l j 32 0 (t / 2) = true)
    (h2 : Analysis.rationalLogIntervalCheck h j 32 (t / 2) 10 = true) :
    (l : ℝ) ≤ Real.exp (t / 2) ∧ Real.exp (t / 2) ≤ h := by
  have hp := (Analysis.rationalLogIntervalCheck_sound h1).2
  have hq := (Analysis.rationalLogIntervalCheck_sound h2).1
  rw [Rat.cast_div, Rat.cast_ofNat] at hp hq
  exact
    ⟨(Real.log_le_iff_le_exp (Rat.cast_pos.mpr hl)).mp hp,
      (Real.le_log_iff_exp_le (Rat.cast_pos.mpr hh)).mp hq⟩

/-- A rational upper bound for exp(t/2) and a logarithm check at
height A place exp(t) below the corrected term before taking maxima. -/
theorem arc_cutoff {A h : ℚ} {t : ℝ} (ha : 0 < A) (j : ℕ) (he : Real.exp (t / 2) ≤ h)
    (hc :
      Analysis.rationalLogIntervalCheck (1 + A / (5569 / 1000)) j 32 0
          ((2713 / 10000 - h ^ 2 / A ^ 2) * A / (361 / 125)) =
        true) :
    Real.exp t ≤ (A : ℝ) ^ 2 * fixedShortCoeff A := by
  have hlog := (Analysis.rationalLogIntervalCheck_sound hc).2
  have hp : 0 < (A : ℝ) := Rat.cast_pos.mpr ha
  push_cast at hlog
  have hh : (h : ℝ) ^ 2 / (A : ℝ) ^ 2 ≤ fixedShortCoeff A := by
    unfold fixedShortCoeff
    rw [show (5.569 : ℝ) = 5569 / 1000 by norm_num only, le_sub_comm, div_mul_eq_mul_div,
      div_le_iff₀ hp]
    linarith only [hlog]
  have hs := pow_le_pow_left₀ (Real.exp_pos _).le he 2
  rw [Real.exp_half, Real.sq_sqrt (Real.exp_pos t).le] at hs
  rw [mul_comm]
  exact hs.trans ((div_le_iff₀ (sq_pos_of_pos hp)).mp hh)

/-- On a full grid interval a rational upper bound on the exponential
at the right endpoint and two affine inequalities bound the curvature. -/
theorem arc_curvature {a b p q r s U R : ℝ} (he : Real.exp (b / 2) ≤ R) (hu : 0 ≤ U)
    (ha : R * ((p - q) * a + (r - s) + 2 * (p - q)) ≤ U)
    (hb : R * ((p - q) * b + (r - s) + 2 * (p - q)) ≤ U) :
    ∀ t ∈ Set.Icc a b, Real.exp (t / 2) * ((p - q) * t + (r - s) + 2 * (p - q)) ≤ U := by
  intro t ht
  rcases le_total ((p - q) * t + (r - s) + 2 * (p - q)) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h).trans hu
  have hx := (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht.2 zero_le_two)).trans he
  apply le_trans (mul_le_mul_of_nonneg_right hx h)
  rcases le_total 0 (R * (p - q)) with hp | hp
  · linarith only [hb, mul_le_mul_of_nonneg_left ht.2 hp]
  linarith only [ha, mul_le_mul_of_nonpos_left ht.1 hp]

end PseudoPrime.PrimeTestBounds.MillerRabin
