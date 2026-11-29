/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogLowCoefficient
public import PseudoPrime.PrimeTestBounds.MillerRabin.CompositeFactorPartition
import PseudoPrime.NumberTheory.PrimeFactorLogMean

/-! # Low coefficient bound for at least four prime factors -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At least four prime factors counted with multiplicity supply a two-prime
divisor whose logarithm is at most half that of the input. -/
theorem exists_prime_pair_log_half {n : ℕ} (hn : 1 < n) (hf : FourFactors n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q ∣ n ∧
      Real.log ((p * q : ℕ) : ℝ) ≤ Real.log n / 2 := by
  have hk : 4 ≤ n.primeFactorsList.length := hf
  obtain ⟨p, q, hp, hq, hd, hm⟩ :=
    NumberTheory.exists_prime_pair_log_mean (Nat.zero_lt_of_lt hn) ((by decide : 2 ≤ 4).trans hk)
  have hkR : (4 : ℝ) ≤ n.primeFactorsList.length := Nat.cast_le.mpr hk
  have hpq := mul_le_mul_of_nonneg_right hkR (Real.log_natCast_nonneg (p * q))
  exact ⟨p, q, hp, hq, hd, by linarith only [hpq.trans hm]⟩

/-- The half-logarithm two-prime divisor gives a small local passing subgroup
or the direct witness three. -/
theorem four_half_log {n : ℕ} (hn : 1 < n) (ho : Odd n) (hf : FourFactors n) :
    3 ∣ n ∨ HalfLogPassData n := by
  obtain ⟨p, q, hp, hq, hd, hl⟩ := exists_prime_pair_log_half hn hf
  rcases prime_pair_local_data hn ho hp hq hd with h3 | ⟨m, hm, hdiv, hle, H, hH, hpass⟩
  · exact Or.inl h3
  · have hlog := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hle)
    exact Or.inr ⟨m, hm, hdiv, hlog.trans hl, H, hH, hpass⟩

/-- The four-factor class satisfies the coefficient four twenty-fifths from
logarithm eight through twenty. The five certified closed cells meet exactly. -/
theorem four_bound_eight_to_twenty : BoundOn FourFactors (4 / 25) 8 20 := by
  exact bound_half_log_8_to20 four_half_log

end PseudoPrime.PrimeTestBounds.MillerRabin
