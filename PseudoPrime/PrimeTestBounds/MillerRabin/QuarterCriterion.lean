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

/-- A quarter-square rejecting prime for each composite input gives a
primality criterion at the same cutoff. The prime direction uses the
existing prime test at the larger log-square cutoff. -/
theorem quarter_criterion_of_witness {n : ℕ} (ho : Odd n)
    (hw : ¬n.Prime → HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2))) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 ((1 / 4 : ℝ) * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine ⟨fun h ↦ Classical.byContradiction fun hc ↦ ?_, fun hp p hprime hb ↦ ?_⟩
  · obtain ⟨p, hp, hb, hfail⟩ := hw hc
    exact hfail (h p hp hb)
  · exact
      prime_pass_of_log_sq ho hp hprime
        (hb.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log n)])))

end PseudoPrime.PrimeTestBounds.MillerRabin
