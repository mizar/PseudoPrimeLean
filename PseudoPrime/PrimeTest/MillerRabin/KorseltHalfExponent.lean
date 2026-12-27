/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.WitnessSubgroup

/-! # Korselt half exponents and canonical sign-subgroup containment

Korselt divisibility gives local half-exponent factorizations.
Equal two-adic valuations identify the ambient half exponent with the
canonical sign exponent and transport every strong pass into that subgroup.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest

/-- For odd n>1, the canonical last negative-stage exponent is (n-1)/2.
Use the canonical two-adic decomposition and divide its positive power of two.
This connects the canonical MR sign exponent to the local half-exponent arithmetic. -/
theorem half_exponent_eq_canonical_sign_exponent {n : ℕ} (hn : 1 < n) (hnOdd : Odd n) :
    (n - 1) / 2 = 2 ^ (padicValNat 2 (n - 1) - 1) * Nat.divMaxPow (n - 1) 2 := by
  obtain ⟨hs, _, hd⟩ := odd_sub_canonical_decomp hn hnOdd
  have he : padicValNat 2 (n - 1) - 1 + 1 = padicValNat 2 (n - 1) := Nat.sub_add_cancel hs
  have hpow : 2 ^ padicValNat 2 (n - 1) = 2 ^ (padicValNat 2 (n - 1) - 1) * 2 := by
    conv_lhs => rw [← he, pow_succ]
  calc
    (n - 1) / 2 = (2 ^ padicValNat 2 (n - 1) * Nat.divMaxPow (n - 1) 2) / 2 :=
      congrArg (fun x : ℕ ↦ x / 2) hd
    _ = ((2 ^ (padicValNat 2 (n - 1) - 1) * Nat.divMaxPow (n - 1) 2) * 2) / 2 := by
      rw [hpow]
      ring_nf
    _ = _ := Nat.mul_div_cancel _ (by decide)

end PseudoPrime.PrimeTest
