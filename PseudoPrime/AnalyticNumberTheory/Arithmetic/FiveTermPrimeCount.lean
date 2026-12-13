/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.ChebyshevPrimeCountLower
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevFiveTerm

/-! # Explicit prime counts from the five-term Chebyshev estimate -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- For `B ≥ 256`, `(4/5) B ≤ pi(B) log B` unconditionally. Combine the
five-term Chebyshev lower bound with the logarithm tangent at 256.
This supplies a stronger product-counting density without a prime table. -/
theorem four_fifths_le_primeCounting_mul_log {B : ℕ} (hB : 256 ≤ B) :
    (4 / 5 : ℝ) * B ≤ (B.primeCounting : ℝ) * Real.log B := by
  have hBR : (256 : ℝ) ≤ B := by exact_mod_cast hB
  have hBp : (0 : ℝ) < B := by linarith only [hBR]
  have ht := Real.log_le_sub_one_of_pos (div_pos hBp (by norm_num only : (0 : ℝ) < 256))
  rw [Real.log_div hBp.ne' (by norm_num only : (256 : ℝ) ≠ 0),
    show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num only, Real.log_pow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  have hs : (9 / 10 : ℝ) ≤ chebyshevSlope := by linarith only [chebyshevSlope_bounds.1]
  have hm := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
  have hp := psi_lower_fiveTerm (show (30 : ℝ) ≤ B by linarith only [hBR])
  have hcount := Chebyshev.psi_le_primeCounting_mul_log B
  have hlog : Real.log 2 ≤ (7 / 10 : ℝ) := by linarith only [Real.log_two_lt_d9]
  nlinarith only [ht, hm, hp, hcount, hlog, hBR]

/-- If `0 < A ≤ 1900001/1000000`, `L > 1`, the cutoff is at least 256,
and `L^(A-b) ≥ (9501/1000) log L`, then `pi(floor(L^A)) ≥ 2 L^b`.
Use the four-fifths prime-count bound and retain the floor loss. -/
theorem two_mul_rpow_le_primeCount_of_exp_gap {L A b : ℝ} (hL : 1 < L) (hA : 0 < A)
    (hA2 : A ≤ 1900001 / 1000000) (hB : 256 ≤ Nat.floor (L ^ A))
    (hgap : (9501 / 1000 : ℝ) * Real.log L ≤ L ^ (A - b)) :
    2 * L ^ b ≤ ((Nat.floor (L ^ A)).primeCounting : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans hL
  have hz : 0 < Real.log L := Real.log_pos hL
  have hpow : 0 ≤ L ^ b := Real.rpow_nonneg hLp.le b
  have hB1 : (1 : ℝ) ≤ Nat.floor (L ^ A) := by exact_mod_cast (le_trans (by decide : 1 ≤ 256) hB)
  have hf := Nat.lt_floor_add_one (L ^ A)
  have hhalf : L ^ A ≤ 2 * (Nat.floor (L ^ A) : ℝ) := by linarith only [hf, hB1]
  have hlogB :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one hB1) (Nat.floor_le (Real.rpow_nonneg hLp.le A))
  rw [Real.log_rpow hLp A] at hlogB
  have hpi := four_fifths_le_primeCounting_mul_log (B := Nat.floor (L ^ A)) hB
  have hm :=
    mul_le_mul_of_nonneg_left hlogB
      (Nat.cast_nonneg ((Nat.floor (L ^ A)).primeCounting) : (0 : ℝ) ≤ _)
  have hg := mul_le_mul_of_nonneg_right hgap hpow
  rw [← Real.rpow_add hLp, sub_add_cancel] at hg
  have hr : 4000 * A ≤ 800 * (9501 / 1000 : ℝ) := by nlinarith only [hA2]
  have hmargin : 0 ≤ (4 / 5 : ℝ) * (9501 / 1000) / 2 - 2 * A := by nlinarith only [hr]
  have hs := mul_nonneg hmargin (mul_nonneg hpow hz.le)
  apply (mul_le_mul_iff_left₀ (mul_pos hA hz)).mp
  nlinarith only [hpi, hm, hhalf, hg, hs]

end PseudoPrime.AnalyticNumberTheory.Arithmetic
