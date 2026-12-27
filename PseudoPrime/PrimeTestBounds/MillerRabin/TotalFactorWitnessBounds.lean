/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PrimePairLogSquareBounds
public import PseudoPrime.NumberTheory.PrimeFactorLogMean

/-! # MR witness bounds using the total number of prime factors -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, any odd composite n greater than one has an actual prime MR
failing base at most 4 log(n)^2 / Omega(n)^2, counting factors with multiplicity.
Select the first two prime factors, apply the local product-modulus theorem,
and square the logarithmic mean bound. No additional lower cutoff is needed. -/
theorem exists_prime_witness_le_cardFactors_log_sq {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ r : ℕ,
      r.Prime ∧
        (r : ℝ) ≤ (4 / (ArithmeticFunction.cardFactors n : ℝ) ^ 2) * (Real.log n) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) := by
  have hkpos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hn
  have hkne : ArithmeticFunction.cardFactors n ≠ 1 := fun h ↦
    hc (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
  have hk2 : 2 ≤ n.primeFactorsList.length :=
    Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.succ_le_of_lt hkpos) hkne.symm)
  obtain ⟨p, q, hp, hq, hd, hm⟩ :=
    NumberTheory.exists_prime_pair_log_mean (Nat.zero_lt_of_lt hn) hk2
  obtain ⟨r, hr, hb, hf⟩ := exists_prime_witness_le_prime_pair_log_sq hn ho hp hq hd hGRH
  have hkR : (0 : ℝ) < ArithmeticFunction.cardFactors n := Nat.cast_pos.mpr hkpos
  have hlog :
    Real.log ((p * q : ℕ) : ℝ) ≤ 2 * Real.log n / (ArithmeticFunction.cardFactors n : ℝ) := by
    apply (le_div_iff₀ hkR).mpr
    simpa only [ArithmeticFunction.cardFactors_apply, mul_comm] using hm
  have hs := pow_le_pow_left₀ (Real.log_natCast_nonneg (p * q)) hlog 2
  have he :
    (2 * Real.log n / (ArithmeticFunction.cardFactors n : ℝ)) ^ 2 =
      (4 / (ArithmeticFunction.cardFactors n : ℝ) ^ 2) * (Real.log n) ^ 2 := by
    ring
  exact ⟨r, hr, hb.trans (hs.trans_eq he), hf⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
