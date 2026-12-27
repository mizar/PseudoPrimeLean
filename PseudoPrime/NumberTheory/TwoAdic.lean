/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Odd parts and gcd identities for two-adic decomposition -/

@[expose] public section

namespace PseudoPrime.NumberTheory.TwoAdic

/-- Multiplying an odd natural number by `2 ^ k` gives executable two-adic valuation `k`.
Add the multiplicities of the two factors and use oddness to discard the second term. -/
theorem val_pow_mul_odd (k : ℕ) {d : ℕ} (hd : Odd d) : padicValNat 2 (2 ^ k * d) = k := by
  rw [Nat.padicValNat_def, Nat.multiplicity_mul (pow_ne_zero k (by decide)) hd.pos.ne',
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hd.not_two_dvd_nat, Nat.add_zero]

end PseudoPrime.NumberTheory.TwoAdic
