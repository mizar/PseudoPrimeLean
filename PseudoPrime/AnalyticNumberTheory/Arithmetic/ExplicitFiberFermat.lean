/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.Heilbronn.ExplicitFiberFermatReduction
public import PseudoPrime.NumberTheory.Heilbronn.ExplicitFiberLogThreshold
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.FiveTermPrimeCount
public import PseudoPrime.Analysis.ExplicitSmoothLogBudgets
public import PseudoPrime.Analysis.ExplicitRationalFloorBudget

/-! # The finite-fiber Fermat witness using the four-fifths prime-count estimate -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- Every odd prime p≥P(76598623) has a prime q at most
(log p)^1.9000007986 whose (p−1)-st power is nontrivial modulo p². -/
theorem exists_prime_pow_ne_one_19000007986_d10 {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hlarge : NumberTheory.Heilbronn.explicitFiniteFiberPrimeThreshold 76598623 ≤ p) :
    ∃ q : ℕ,
      q.Prime ∧
        (q : ℝ) ≤ (Real.log p) ^ (19000007986 / 10000000000 : ℝ) ∧
        (q : ZMod (p ^ 2)) ^ (p - 1) ≠ 1 := by
  have hp := (Fact.out : p.Prime).pos
  have hLp : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
  have hz := NumberTheory.Heilbronn.le_log_log_53000000 (Nat.le_refl 76598623) hlarge
  have hlogLower := Analysis.pow_10_12_le_of_log_ge_53000000 hLp hz
  have hlogScale := Analysis.pow_10_20_le_of_log_ge_53000000 hLp hz
  have hgap :=
    Analysis.smooth_scale_19_10_gap_of_log_lower_bound hlogLower hz
      (by norm_num only : (0 : ℝ) < 53000000)
      (by norm_num only : (0 : ℝ) ≤ 19000007986 / 10000000000)
      (by norm_num only :
        (99999954008 / 100000000000 : ℝ) * (19000007986 / 10000000000) +
            (19000007986 / 10000000000) * (2 / 53000000) <
          19 / 10)
  have hL1 : 1 ≤ Real.log p := by linarith only [hlogLower]
  have hpow : Real.log p ≤ (Real.log p) ^ (19000007986 / 10000000000 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num only : (1 : ℝ) ≤ 19000007986 / 10000000000)
  have hB : 64 ^ 4 ≤ Nat.floor ((Real.log p) ^ (19000007986 / 10000000000 : ℝ)) := by
    apply Nat.le_floor
    norm_num only [Nat.cast_pow, Nat.cast_ofNat]
    nlinarith only [hlogLower, hpow]
  have hC : 0 < Nat.floor ((p : ℝ) ^ (900000000000000001 / 1000000000000000000 : ℝ)) :=
    Nat.lt_of_lt_of_le (by decide : 0 < 1)
      (Nat.le_floor
        (by
          simpa only [Nat.cast_one] using
            Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.succ_le_of_lt hp))
              (by norm_num only : (0 : ℝ) ≤ 900000000000000001 / 1000000000000000000)))
  have hpowergap :
    (13381 / 1000 : ℝ) * Real.log (Real.log p) ≤
      (Real.log p) ^ ((19000007986 / 10000000000 : ℝ) - 1900000414 / 1000000000) := by
    rw [show (19000007986 / 10000000000 : ℝ) - 1900000414 / 1000000000 = 3846 / 10000000000 by
        norm_num only]
    rw [Real.rpow_def_of_pos hLp]
    simpa only [mul_comm] using Analysis.mul_13381_1000_le_exp_gap_3846_d10 hz
  have hMp :=
    two_mul_rpow_le_primeCount_of_exp_gap (b := 1900000414 / 1000000000)
      (lt_of_lt_of_le (by norm_num only : (1 : ℝ) < 10 ^ 12) hlogLower)
      (by norm_num only : (0 : ℝ) < 19000007986 / 10000000000)
      (by norm_num only : (19000007986 / 10000000000 : ℝ) ≤ 1900001 / 1000000)
      ((by norm_num only : 256 ≤ 64 ^ 4).trans hB)
      ((mul_le_mul_of_nonneg_right (by norm_num only : (9501 / 1000 : ℝ) ≤ 13381 / 1000)
            (Real.log_nonneg hL1)).trans
        hpowergap)
  exact
    NumberTheory.Heilbronn.exists_prime_pow_ne_one_19000007986_d10_smooth hodd
      (Nat.le_refl 76598623) hlarge (by linarith only [hlogLower])
      (Nat.lt_of_lt_of_le (by decide : 0 < 64 ^ 4) hB) hC (by linarith only [hz]) hMp hgap
      (fun k hcut ↦ Analysis.rational_cutoff_19_10_le_prime_mul_floor hp hlogScale hcut)

end PseudoPrime.AnalyticNumberTheory.Arithmetic
