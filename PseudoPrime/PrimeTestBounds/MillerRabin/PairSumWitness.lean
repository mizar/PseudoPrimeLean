/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticPairSign
public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
public import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! # Rejecting prime bases from a sum of two prime factors -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Equal valuations for two odd primes imply that their product is one
modulo four. The valuation equality transfers divisibility by four. -/
private theorem pair_mod_four_of_valuation {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p)
    (hoq : Odd q) (hv : padicValNat 2 (p - 1) = padicValNat 2 (q - 1)) : (p * q) % 4 = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpn : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.one_lt).ne'
  have hqn : q - 1 ≠ 0 := (Nat.sub_pos_of_lt hq.one_lt).ne'
  have he : 4 ∣ p - 1 ↔ 4 ∣ q - 1 := by
    change 2 ^ 2 ∣ p - 1 ↔ 2 ^ 2 ∣ q - 1
    rw [multiplicity_dvd_iff_le hpn, multiplicity_dvd_iff_le hqn, ← Nat.padicValNat_def, ←
      Nat.padicValNat_def, hv]
  have heq : p % 4 = 1 ↔ q % 4 = 1 := by
    rw [← Nat.modEq_iff_dvd' hp.one_lt.le, ← Nat.modEq_iff_dvd' hq.one_lt.le] at he
    exact (eq_comm.trans he).trans eq_comm
  have hcases := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hoq)
  have hmod : p % 4 = q % 4 := by
    by_cases h : q % 4 = 1
    · exact (heq.mpr h).trans h.symm
    have hp3 := (Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hop)).resolve_left (mt heq.mp h)
    exact hp3.trans (hcases.resolve_left h).symm
  rw [Nat.mul_mod, hmod]
  rcases hcases with h | h <;> rw [h]

/-- If a prime `ℓ ≡ 3 mod 4` divides `p + q` and does not divide `p`, then
the Jacobi symbol of `ℓ` at the pair level `pq ≡ 1 mod 4` is minus one. -/
private theorem jacobi_pair_sum_eq_neg_one {p q ℓ : ℕ} (hℓ : ℓ.Prime) (hm : ℓ % 4 = 3)
    (hprod : (p * q) % 4 = 1) (hd : ℓ ∣ p + q) (hnd : ¬ℓ ∣ p) : jacobiSym (ℓ : ℤ) (p * q) = -1 := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  have ho := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hm)
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho hprod, ← jacobiSym.legendreSym.to_jacobiSym]
  have hz : (q : ZMod ℓ) = -(p : ZMod ℓ) := by
    have h := (ZMod.natCast_eq_zero_iff (p + q) ℓ).mpr hd
    rw [Nat.cast_add] at h
    exact eq_neg_of_add_eq_zero_right h
  have hpz : (p : ZMod ℓ) ≠ 0 := fun h ↦ hnd ((ZMod.natCast_eq_zero_iff p ℓ).mp h)
  have hcast : (((p * q : ℕ) : ℤ) : ZMod ℓ) = ((-((p : ℤ) ^ 2) : ℤ) : ZMod ℓ) := by
    push_cast
    rw [hz]
    ring
  change quadraticChar (ZMod ℓ) (((p * q : ℕ) : ℤ) : ZMod ℓ) = -1
  rw [hcast]
  change legendreSym ℓ (-((p : ℤ) ^ 2)) = -1
  rw [legendreSym.at_neg (ho.ne_two_of_dvd_nat dvd_rfl),
    legendreSym.sq_one' ℓ (by simpa only [Int.cast_natCast] using hpz), mul_one,
    ZMod.χ₄_nat_three_mod_four hm]

/-- A prime `ℓ ≡ 3 mod 4` dividing the sum of two distinct odd prime factors
with matching valuations and Korselt divisibilities rejects strong MR. The
Jacobi character handles coprime bases and the prime-factor rule handles the rest. -/
theorem pair_sum_prime_rejects {n p q ℓ : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hop : Odd p) (hoq : Odd q) (hpn : p ∣ n) (hqn : q ∣ n) (hpk : p - 1 ∣ n - 1)
    (hqk : q - 1 ∣ n - 1) (hv : padicValNat 2 (p - 1) = padicValNat 2 (q - 1)) (hℓ : ℓ.Prime)
    (hm : ℓ % 4 = 3) (hd : ℓ ∣ p + q) : ¬PrimeTest.StrongMillerRabinPass n (ℓ : ZMod n) := by
  by_cases hℓn : ℓ ∣ n
  · exact PrimeTest.strongMillerRabinPass_not_of_prime_dvd hn ho hℓ hℓn
  intro hpass
  let : NeZero n := ⟨(Nat.zero_lt_one.trans hn).ne'⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < p) := ⟨hp.two_le.lt_of_ne (hop.ne_two_of_dvd_nat dvd_rfl).symm⟩
  let : Fact (2 < q) := ⟨hq.two_le.lt_of_ne (hoq.ne_two_of_dvd_nat dvd_rfl).symm⟩
  have hcop : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr (fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have hone :=
    pair_character_nat_eq_one hn ho hop hoq hpn hqn (hcop.mul_dvd_of_dvd_of_dvd hpn hqn) hpk hqk
      hv.symm ℓ hpass
  have he := NumberTheory.complexJacobiNumeratorCharacter_apply_int (p * q) (hop.mul hoq) (ℓ : ℤ)
  rw [Int.cast_natCast, hone,
    jacobi_pair_sum_eq_neg_one hℓ hm (pair_mod_four_of_valuation hp hq hop hoq hv) hd
      (fun h ↦ hℓn (h.trans hpn)),
    Int.cast_neg, Int.cast_one] at he
  have hre := congrArg Complex.re he
  norm_num only [Complex.one_re, Complex.neg_re] at hre

/-- A pair-sum prime strictly below the quarter cutoff is an actual rejecting
prime strictly below that cutoff. The strict bound can be retained by callers. -/
theorem pair_sum_quarter_witness {n p q ℓ : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hop : Odd p) (hoq : Odd q) (hpn : p ∣ n) (hqn : q ∣ n)
    (hpk : p - 1 ∣ n - 1) (hqk : q - 1 ∣ n - 1) (hv : padicValNat 2 (p - 1) = padicValNat 2 (q - 1))
    (hℓ : ℓ.Prime) (hm : ℓ % 4 = 3) (hd : ℓ ∣ p + q)
    (hcut : (ℓ : ℝ) < (1 / 4 : ℝ) * Real.log n ^ 2) :
    ∃ a : ℕ,
      a.Prime ∧
        (a : ℝ) < (1 / 4 : ℝ) * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (a : ZMod n) := by
  exact ⟨ℓ, hℓ, hcut, pair_sum_prime_rejects hn ho hp hq hpq hop hoq hpn hqn hpk hqk hv hℓ hm hd⟩

/-- A strict quarter witness also satisfies the public real-cutoff interface. -/
theorem hasRejectingPrime_of_strict_quarter {n : ℕ}
    (h :
      ∃ a : ℕ,
        a.Prime ∧
          (a : ℝ) < (1 / 4 : ℝ) * Real.log n ^ 2 ∧
          ¬PrimeTest.StrongMillerRabinPass n (a : ZMod n)) :
    HasRejectingPrime n ((1 / 4 : ℝ) * Real.log n ^ 2) := by
  obtain ⟨a, ha, hb, hr⟩ := h
  exact ⟨a, ha, hb.le, hr⟩

/-- For a Carmichael number, Korselt's criterion supplies both local
divisibilities. A prime congruent to three modulo four that divides the sum of
two distinct prime factors with equal two-adic valuations rejects strong MR. -/
theorem carmichael_pair_sum_rejects {n p q ℓ : ℕ} (hc : n.IsCarmichael) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n)
    (hv : padicValNat 2 (p - 1) = padicValNat 2 (q - 1)) (hℓ : ℓ.Prime) (hm : ℓ % 4 = 3)
    (hd : ℓ ∣ p + q) : ¬PrimeTest.StrongMillerRabinPass n (ℓ : ZMod n) :=
  pair_sum_prime_rejects (Nat.one_lt_two.trans hc.two_lt) hc.odd hp hq hpq (hc.odd.of_dvd_nat hpn)
    (hc.odd.of_dvd_nat hqn) hpn hqn (hc.prime_sub_one_dvd hp hpn) (hc.prime_sub_one_dvd hq hqn) hv
    hℓ hm hd

/-- A pair-sum prime below the quarter cutoff for a Carmichael number supplies
a strict rejecting-prime bound with the original prime as the witness. -/
theorem carmichael_pair_sum_quarter {n p q ℓ : ℕ} (hc : n.IsCarmichael) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n)
    (hv : padicValNat 2 (p - 1) = padicValNat 2 (q - 1)) (hℓ : ℓ.Prime) (hm : ℓ % 4 = 3)
    (hd : ℓ ∣ p + q) (hcut : (ℓ : ℝ) < (1 / 4 : ℝ) * Real.log n ^ 2) :
    ∃ a : ℕ,
      a.Prime ∧
        (a : ℝ) < (1 / 4 : ℝ) * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (a : ZMod n) :=
  ⟨ℓ, hℓ, hcut, carmichael_pair_sum_rejects hc hp hq hpq hpn hqn hv hℓ hm hd⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
