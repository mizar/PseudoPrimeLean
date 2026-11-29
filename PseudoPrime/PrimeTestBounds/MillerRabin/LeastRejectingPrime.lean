/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
import Mathlib.Data.Nat.Find

/-! # Least prime rejecting bases from witness bounds -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- If some prime base up to the cutoff rejects, the least rejecting prime
also lies below that cutoff. Natural-number well-ordering chooses the base. -/
public theorem HasRejectingPrime.exists_least {n : ℕ} {cutoff : ℝ}
    (h : HasRejectingPrime n cutoff) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ cutoff ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  classical
  obtain ⟨p, hp, hb, hf⟩ := h
  have hex : ∃ r : ℕ, r.Prime ∧ ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) := ⟨p, hp, hf⟩
  exact
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      (Nat.cast_le.mpr (Nat.find_min' hex ⟨hp, hf⟩)).trans hb, fun r hr hr' ↦
      Nat.find_min' hex ⟨hr, hr'⟩⟩

/-- A bounded rejecting prime yields a least rejecting prime with the same
bound. This bridge lets the endpoint witness theorems expose minimum-witness
results without repeating the `Nat.find` argument. -/
public theorem exists_least_prime_reject_of_exists_prime_reject {N : ℕ} [NeZero N] {B : ℝ}
    (h : ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ B ∧ ¬PrimeTest.StrongMillerRabinPass N (p : ZMod N)) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) ≤ B ∧
        ¬PrimeTest.StrongMillerRabinPass N (p : ZMod N) ∧
        ∀ q : ℕ, q.Prime → ¬PrimeTest.StrongMillerRabinPass N (q : ZMod N) → p ≤ q := by
  obtain ⟨p, hp, hf, hb, hmin⟩ := HasRejectingPrime.exists_least h
  exact ⟨p, hp, hb, hf, hmin⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
