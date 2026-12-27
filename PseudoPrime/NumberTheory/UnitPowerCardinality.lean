/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorization.Induction

/-! # Cardinalities and negative fibers of power maps on modular units -/

@[expose] public section

namespace PseudoPrime.NumberTheory

/-- For an odd prime p and positive exponent a, the E-power kernel on units modulo p^a
has cardinality gcd(p^(a-1)*(p-1), E). Cyclicity of the unit group reduces the count to
its totient. This supplies the local kernel factors in Miller–Rabin subgroup counts. -/
theorem card_unitPowerKernel_prime_pow {p a E : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a) :
    Nat.card (powMonoidHom E : (ZMod (p ^ a))ˣ →* (ZMod (p ^ a))ˣ).ker =
      (p ^ (a - 1) * (p - 1)).gcd E := by
  let : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let : IsCyclic (ZMod (p ^ a))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 a
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp ha]

/-- If p and q are primes with p<q, q-1 cannot divide p*q-1. Subtract the multiple
p*(q-1) to obtain divisibility of p-1, which is positive and smaller than q-1.
This excludes the minimal local power-image size in the two-prime MR branch. -/
theorem not_sub_one_dvd_prime_mul_sub_one_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hd : q - 1 ∣ p * q - 1) : False := by
  have hn1 : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
  have heq : p * q - 1 = p * (q - 1) + (p - 1) := by
    nlinarith only [Nat.sub_add_cancel hp.one_lt.le, Nat.sub_add_cancel hq.one_lt.le,
      Nat.sub_add_cancel hn1]
  have hmul : q - 1 ∣ p * (q - 1) := dvd_mul_left _ _
  rw [heq] at hd
  have hsmall := (Nat.dvd_add_iff_right hmul).mpr hd
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hsmall
  have hlt : p - 1 < q - 1 := Nat.sub_lt_sub_right hp.one_lt.le hpq
  exact (not_lt_of_ge hle) hlt

/-- If a nonzero exponent E has smaller 2-adic valuation than N, then N/gcd(N,E)
is even. The gcd valuation is bounded by that of E, and the quotient retains a
positive 2-adic valuation. This certifies an even image for a cyclic power map. -/
theorem two_dvd_div_gcd_of_twoAdic_lt {N E : ℕ} (hE : E ≠ 0)
    (hv : padicValNat 2 E < padicValNat 2 N) : 2 ∣ N / N.gcd E := by
  simp only [Nat.padicValNat_def] at hv
  have hg : multiplicity 2 (N.gcd E) ≤ multiplicity 2 E :=
    (multiplicity_dvd_iff_le hE).mp ((pow_multiplicity_dvd 2 _).trans (Nat.gcd_dvd_right N E))
  apply dvd_of_one_le_multiplicity
  rw [Nat.multiplicity_div_of_dvd (Nat.gcd_dvd_left N E)]
  exact Nat.sub_pos_of_lt (lt_of_le_of_lt hg hv)

/-- For an odd prime p not dividing E and a positive exponent a, the E-power
image modulo p^a has cardinality p^(a-1)*(p-1)/gcd(p-1,E). The p-power factor
is coprime to E and cancels from the kernel gcd. This retains the multiplicity
factor needed to exclude small global MR subgroup indices. -/
theorem card_unitPowerImage_prime_pow_of_not_dvd {p a E : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0 < a) (hpE : ¬p ∣ E) :
    Nat.card (powMonoidHom E : (ZMod (p ^ a))ˣ →* (ZMod (p ^ a))ˣ).range =
      p ^ (a - 1) * ((p - 1) / (p - 1).gcd E) := by
  let : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let : IsCyclic (ZMod (p ^ a))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 a
  rw [IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp ha,
    Nat.Coprime.gcd_mul_left_cancel (p - 1) ((hp.coprime_iff_not_dvd.mpr hpE).pow_left _),
    Nat.mul_div_assoc _ (Nat.gcd_dvd_left (p - 1) E)]

end PseudoPrime.NumberTheory
