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
  have ht := fiveTerm_tangent_lower (show (0 : ℝ) < B by linarith only [hBR]) 8
  norm_num only [Nat.cast_ofNat] at ht
  have hp := psi_lower_fiveTerm (show (30 : ℝ) ≤ B by linarith only [hBR])
  exact le_trans (by linarith only [ht, hp, hBR]) (Chebyshev.psi_le_primeCounting_mul_log B)

/-- For `y ≥ 256` after rounding down, the floor retains at least half of `y`.
Monotonicity of the logarithm lets us use the real endpoint in the count bound. -/
private theorem primeCount_floor_log {y : ℝ} (hy : 256 ≤ ⌊y⌋₊) :
    2 / 5 * y ≤ (⌊y⌋₊.primeCounting : ℝ) * Real.log y := by
  have hf := le_trans (by decide : 1 ≤ 256) hy
  have h1 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hf
  have hpos := zero_lt_one.trans_le h1
  have hy0 := zero_le_one.trans ((Nat.one_le_floor_iff y).mp hf)
  have hlog := Real.log_le_log hpos (Nat.floor_le hy0)
  have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg ⌊y⌋₊.primeCounting)
  linarith only [four_fifths_le_primeCounting_mul_log hy, hm, Nat.lt_floor_add_one y, h1]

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
  have hpi := primeCount_floor_log hB
  rw [Real.log_rpow hLp A] at hpi
  have hg := mul_le_mul_of_nonneg_right hgap hpow
  rw [← Real.rpow_add hLp, sub_add_cancel] at hg
  have hm : 2 * A ≤ (2 / 5 : ℝ) * (9501 / 1000) := by linarith only [hA2]
  have hs := mul_le_mul_of_nonneg_right hm (mul_nonneg hpow hz.le)
  apply (mul_le_mul_iff_left₀ (mul_pos hA hz)).mp
  linarith only [hpi, hg, hs]

end PseudoPrime.AnalyticNumberTheory.Arithmetic
