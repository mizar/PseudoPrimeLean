/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.SquareGroupedSupply
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed373Bounds
import PseudoPrime.PrimeTestBounds.MillerRabin.SquareDivisorBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSquareRange425
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSquare63
import PseudoPrime.PrimeTestBounds.MillerRabin.SquareFactorStageLogs

/-! # Square-divisor coverage through logarithmic scale 100 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Extend a witness up to base B to the next grouped count. Beyond B the logarithm
certificate at B + 1 makes the budget strict. The grouped-product count then
dominates the local kernel and supplies a rejecting prime at most 1849. -/
private theorem grouped_step {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime) (hdiv : p ^ 2 ∣ n)
    (B k : ℕ) (hcost : ((500 + k * 76 : ℕ) : ℝ) / 10 < 2 * Real.log ((B + 1 : ℕ) : ℝ))
    (prev : p ≤ B → HasRejectingPrime n 1849) (hmax : p ≤ Nat.choose (209 + k) k * 68854718408873) :
    HasRejectingPrime n 1849 := by
  by_cases h : p ≤ B
  · exact prev h
  have hx :=
    square_factor_budget_of_log (Nat.succ_pos B) (Nat.succ_le_of_lt (Nat.lt_of_not_ge h)) hcost
  obtain ⟨r, hr, hb, hf⟩ :=
    exists_prime_reject_square_seed1849 hn ho hp hdiv 500 k 68854718408873 primeSeed373_count_500
      hmax hx
  exact ⟨r, hr, Nat.cast_le.mpr hb, hf⟩

-- Comparing the four explicit counts unfolds Nat.choose (209 + k) k for k up to 4.
set_option maxRecDepth 32768 in
/-- Four grouped counts with degrees one through four extend the cutoff 373
to a fixed rejecting prime at most 1849 for bases up to the fourth count.
The count at each degree is the base threshold for the following degree. -/
private theorem grouped_witness {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) (hmax : p ≤ 5740367265529711488345) : HasRejectingPrime n 1849 := by
  refine grouped_step hn ho hp hdiv 107800324235299746260 4 ?_ ?_ hmax
  · change (804 : ℕ) / (10 : ℝ) < 2 * Real.log ((107800324235299746261 : ℕ) : ℝ)
    norm_num only [Nat.cast_ofNat]
    linarith only [square_factor_stage_log5]
  intro hmax
  refine grouped_step hn ho hp hdiv 1525476286348581315 3 ?_ ?_ hmax
  · change (728 : ℕ) / (10 : ℝ) < 2 * Real.log ((1525476286348581316 : ℕ) : ℝ)
    norm_num only [Nat.cast_ofNat]
    linarith only [square_factor_stage_log4]
  intro hmax
  refine grouped_step hn ho hp hdiv 14459490865863330 2 ?_ ?_ hmax
  · change (652 : ℕ) / (10 : ℝ) < 2 * Real.log ((14459490865863331 : ℕ) : ℝ)
    norm_num only [Nat.cast_ofNat]
    linarith only [square_factor_stage_log3]
  intro hmax
  refine grouped_step hn ho hp hdiv 68854718408873 1 ?_ ?_ hmax
  · change (576 : ℕ) / (10 : ℝ) < 2 * Real.log ((68854718408874 : ℕ) : ℝ)
    norm_num only [Nat.cast_ofNat]
    linarith only [square_factor_stage_log2]
  intro hmax
  exact (square_witness_373_of_le hn ho hp hdiv hmax).mono (by norm_num only)

/-- For logarithms through 100, the square divisor base lies below the fourth
grouped count by the lower logarithm certificate at the last threshold. -/
private theorem square_witness_1849 {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) (hU : Real.log n ≤ 100) : HasRejectingPrime n 1849 := by
  apply grouped_witness hn ho hp hdiv
  apply square_factor_le_of_log_bound hn hp hdiv (by decide)
  norm_num only [Nat.cast_ofNat]
  linarith only [hU, square_factor_stage_log6]

/-- Every odd input with a prime-square divisor and logarithm in [8, 100] admits
a rejecting prime at most three tenths of its squared logarithm. Use the quarter
bound through 42.5, indexed prime counts through 80.5 and grouped counts thereafter. -/
theorem exists_prime_reject_03_square_8_to_100 {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) (hL : (8 : ℝ) ≤ Real.log n) (hU : Real.log n ≤ 100) :
    ∃ r : ℕ,
      r.Prime ∧
        (r : ℝ) ≤ (3 / 10 : ℝ) * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) := by
  by_cases h : Real.log n ≤ 85 / 2
  · exact
      (quarter_square_8_425 hn ho hp hdiv hL h).mono
        (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  by_cases hmid : Real.log n ≤ 161 / 2
  · exact exists_prime_reject_03_square_mid hn ho hp hdiv (le_of_not_ge h) hmid
  exact (square_witness_1849 hn ho hp hdiv hU).mono (by nlinarith only [hmid])

end PseudoPrime.PrimeTestBounds.MillerRabin
