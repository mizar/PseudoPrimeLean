/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeLogSquareBounds

/-! # The primality criterion obtained from a quarter-square witness -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A prime base up to the log-square cutoff or two passes for every odd prime. -/
theorem prime_pass_of_log_sq {n p : ℕ} (ho : Odd n) (hn : n.Prime) (hp : p.Prime)
    (hb : (p : ℝ) ≤ max 2 (Real.log n ^ 2)) : PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  rcases le_max_iff.mp hb with htwo | hlarge
  · have hp2 : p = 2 := Nat.le_antisymm (by exact_mod_cast htwo) hp.two_le
    subst p
    exact
      PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass.mp
        (PrimeTest.strongMillerRabinBase2_of_prime_of_ne_two hn (ho.ne_two_of_dvd_nat dvd_rfl))
  · by_contra hnot
    exact
      no_prime_millerRabin_witness_le_log_sq_of_prime ho hn
        ⟨p, hp, hlarge, PrimeTest.not_strongMillerRabinPass_iff.mp hnot⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
