/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareSeed43Stage197
public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime

/-! # Three-stage weighted square-divisor coverage through scale 25 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For an odd input with a prime-square divisor and logarithm at most 25,
the three checked weighted budgets supply a rejecting prime at most 43. -/
theorem square_witness_43_to_25 {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) (hU : Real.log n ≤ 25) : HasRejectingPrime n 43 := by
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
  by_cases hpSmall : p ≤ 43
  · exact
      ⟨p, hp, Nat.cast_le.mpr hpSmall,
        PrimeTest.strongMillerRabinPass_not_of_prime_dvd hn ho hp hpn⟩
  · by_cases hpMedium : p ≤ 809
    · obtain ⟨r, hr, hb, hf⟩ :=
        exists_prime_reject_square_seed43 hn ho hp hdiv hpMedium
          (square_factor_budget_77 (prime_ge_47_of_gt_43 hp (Nat.lt_of_not_ge hpSmall)))
      exact ⟨r, hr, Nat.cast_le.mpr hb, hf⟩
    · by_cases hpNext : p ≤ 19639
      · have hp810 : 810 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_not_ge hpMedium)
        obtain ⟨r, hr, hb, hf⟩ :=
          exists_prime_reject_square_seed43_133 hn ho hp hdiv hpNext
            (square_factor_budget_133 hp810)
        exact ⟨r, hr, Nat.cast_le.mpr hb, hf⟩
      · have hp19640 : 19640 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_not_ge hpNext)
        obtain ⟨r, hr, hb, hf⟩ :=
          exists_prime_reject_square_seed43_197 hn ho hp hdiv (square_factor_le_335463 hn hdiv hU)
            (square_factor_budget_197 hp19640)
        exact ⟨r, hr, Nat.cast_le.mpr hb, hf⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
