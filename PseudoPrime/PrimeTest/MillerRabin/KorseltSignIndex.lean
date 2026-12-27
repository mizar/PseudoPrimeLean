/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.KorseltHalfExponent

/-! # Exact index four for three local half-exponent sign factors

Each local power image has cardinality two. CRT and the common-sign fiber
formula give index four for three pairwise coprime odd prime factors.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest

/-- An odd multiple of a local half exponent has totient-to-gcd ratio two.
Factor the gcd by p/2 and use coprimality of the odd quotient with two.
This is the local image-size certificate used by the exact index formula. -/
theorem totient_div_gcd_eq_two_of_local_half_odd {p E k : ℕ} [Fact p.Prime] [Fact (2 < p)]
    (hpOdd : Odd p) (hk : Odd k) (hE : E = (p / 2) * k) : p.totient / p.totient.gcd E = 2 := by
  have hp : p.Prime := Fact.out
  have hp2 : p / 2 * 2 = p - 1 := by
    obtain ⟨m, hm⟩ := hpOdd
    rw [hm, Nat.mul_add_div (by decide : 0 < 2)]
    simp only [Nat.div_eq_of_lt (by decide : 1 < 2), Nat.add_zero]
    rw [Nat.add_sub_cancel_right]
    exact Nat.mul_comm m 2
  have hhalf : 0 < p / 2 := Nat.div_pos (Nat.le_of_lt (Fact.out : 2 < p)) (by decide)
  rw [Nat.totient_prime hp, hE, ← hp2, Nat.gcd_mul_left, hk.coprime_two_left.gcd_eq_one,
    Nat.mul_one, Nat.mul_div_cancel_left _ hhalf]

/-- The local half-exponent odd-multiple power map has a two-element image.
Apply the cyclic prime-unit-group cardinality formula and the exact gcd ratio.
This counts the local factors in the CRT power image. -/
theorem card_unitPowerImage_eq_two_of_local_half_odd {p E k : ℕ} [Fact p.Prime] [Fact (2 < p)]
    (hpOdd : Odd p) (hk : Odd k) (hE : E = (p / 2) * k) :
    Nat.card (powMonoidHom E : (ZMod p)ˣ →* (ZMod p)ˣ).range = 2 := by
  rw [IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    totient_div_gcd_eq_two_of_local_half_odd hpOdd hk hE]

end PseudoPrime.PrimeTest
