/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LeastPassingCarmichael
import Mathlib.Tactic.Ring

/-! # Divisor parameterization of the second factor -/

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- If the largest factor predecessor divides the first two factors' product minus
one with quotient `k`, Korselt divisibility at the middle factor gives another
divisor of a number depending only on the first factor and `k`. -/
private theorem middle_factor_dvd {p q s k : ℕ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hk : p * q - 1 = (s - 1) * k) (hdq : q - 1 ∣ p * q * s - 1) : q - 1 ∣ (p - 1) * (p + k) := by
  let A := p * q
  have hA := Nat.mul_pos hp hq
  have hsum : (s - 1) * A + (A - 1) = A * s - 1 := by
    apply Nat.eq_sub_of_add_eq
    rw [Nat.add_assoc, Nat.sub_add_cancel hA, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hs, mul_comm]
  have hmul : (A - 1) * (A + k) = k * (A * s - 1) := by
    calc
      (A - 1) * (A + k) = (A - 1) * A + (A - 1) * k := Nat.mul_add ..
      _ = ((s - 1) * k) * A + (A - 1) * k := congrArg (fun v : ℕ ↦ v * A + (A - 1) * k) hk
      _ = k * ((s - 1) * A + (A - 1)) := by ring
      _ = k * (A * s - 1) := congrArg (k * ·) hsum
  have hmod : q ≡ 1 [MOD q - 1] := Nat.modEq_sub hq
  have hAmod : A ≡ p [MOD q - 1] := (hmod.mul_left p).trans (by rw [mul_one])
  have hsub : A - 1 ≡ p - 1 [MOD q - 1] := by
    apply Nat.ModEq.add_right_cancel' 1
    rwa [Nat.sub_add_cancel hA, Nat.sub_add_cancel hp]
  have he := hsub.mul (hAmod.add_right k)
  rw [hmul] at he
  exact
    Nat.dvd_of_mod_eq_zero (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdq k)))

/-- Enumerate possible pairs of later factors of a three-factor Carmichael
number at most `B` starting at prime `p`. Scan the quotient `k` of `p*q-1`
by `s-1`, and take `q-1` from the divisors of `(p-1)*(p+k)`. The output may
include composite factors, which callers can reject separately. -/
public def carmichaelTriplePairs (p B : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (p - 1)).biUnion fun k ↦
    let pairs :=
      (pairedDivisors ((p - 1) * (p + k))).image fun d ↦ (d + 1, (p * (d + 1) - 1) / k + 1)
    pairs.filter fun (q, s) ↦
      p < q ∧ q < s ∧ p * q * s ≤ B ∧ k ∣ p * q - 1 ∧ p - 1 ∣ p * q * s - 1 ∧ q - 1 ∣ p * q * s - 1

/-- A bounded Carmichael product of three increasing primes supplies an entry
in the quotient scan. The first factor bounds the quotient, and Korselt
divisibility implies the divisor condition for the middle factor. -/
public theorem mem_carmichaelTriplePairs {p q s B : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p < q) (hqs : q < s) (hc : Nat.IsCarmichael (p * q * s)) (hb : p * q * s ≤ B) :
    (q, s) ∈ carmichaelTriplePairs p B := by
  obtain ⟨k, hk⟩ := carmichael_last_prime_dvd hc hs
  have hA : 1 < p * q := hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hq.pos)
  have hkpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hk
    exact (Nat.sub_ne_zero_of_lt hA) hk
  have hkmax : k < p := by
    apply lt_of_not_ge
    intro h
    have hprod : p * q ≤ (s - 1) * k := by
      rw [mul_comm p q]
      exact Nat.mul_le_mul (Nat.le_sub_one_of_lt hqs) h
    rw [← hk] at hprod
    exact (Nat.not_le_of_lt (Nat.sub_lt (zero_lt_one.trans hA) (by decide))) hprod
  have hpd := hc.prime_sub_one_dvd hp ((dvd_mul_right p q).trans (dvd_mul_right _ s))
  have hqd := hc.prime_sub_one_dvd hq ((dvd_mul_left q p).trans (dvd_mul_right _ s))
  have hmiddle := middle_factor_dvd hp.pos hq.pos hs.pos hk hqd
  have hpositive :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (hp.pos.trans_le (Nat.le_add_right p k))
  have hdivisors : q - 1 ∈ pairedDivisors ((p - 1) * (p + k)) := by
    rw [pairedDivisors_eq, Nat.mem_divisors]
    exact ⟨hmiddle, hpositive.ne'⟩
  have hdivide : (p * q - 1) / k + 1 = s := by
    rw [hk, Nat.mul_div_cancel _ hkpos, Nat.sub_add_cancel hs.one_lt.le]
  apply Finset.mem_biUnion.mpr
  refine
    ⟨k, Finset.mem_Icc.mpr ⟨hkpos, Nat.le_sub_one_of_lt hkmax⟩,
      Finset.mem_filter.mpr ⟨?_, hpq, hqs, hb, ?_, hpd, hqd⟩⟩
  · apply Finset.mem_image.mpr
    exact ⟨q - 1, hdivisors, by rw [Nat.sub_add_cancel hq.one_lt.le, hdivide]⟩
  · exact hk ▸ dvd_mul_left k (s - 1)

/-- Cover a first-prime branch by the quotient scan when the bound excludes
four factors. Each branch member is the product of the first prime and a
pair in the scan. -/
public theorem carmichael_branch_mem_triplePairs {p B n : ℕ} (hp : p ∈ Nat.primesLE B.sqrt)
    (hB : 2 ≤ B) (hpow : B < p ^ 4) (hn : n ∈ carmichaelSearchBranch B p) :
    ∃ q s : ℕ, (q, s) ∈ carmichaelTriplePairs p B ∧ q.Prime ∧ s.Prime ∧ n = p * q * s := by
  have hpp := Nat.prime_of_mem_primesLE hp
  obtain ⟨hc, hb⟩ :=
    mem_carmichaelSearch_iff.mp ((mem_carmichaelSearch_iff_branch hB).mpr ⟨p, hp, hn⟩)
  obtain ⟨q, s, hpq, hqs, hqp, hsp, rfl⟩ := carmichael_branch_three_factors hpp hpow hn
  exact ⟨q, s, mem_carmichaelTriplePairs hpp hqp hsp hpq hqs hc hb, hqp, hsp, rfl⟩

/-- A branch in which four factors exceed the search bound can be checked
by testing only the prime pairs in the quotient scan. -/
public theorem checkCarmichaelBranch_of_triplePairs {W : Finset ℕ} {B p : ℕ}
    (hp : p ∈ Nat.primesLE B.sqrt) (hB : 2 ≤ B) (hpow : B < p ^ 4)
    (h :
      ∀ q s : ℕ,
        (q, s) ∈ carmichaelTriplePairs p B →
          q.Prime →
          s.Prime →
          W.sort.all (PrimeTest.strongMillerRabinWithBase (p * q * s)) = true → B ≤ p * q * s) :
    checkCarmichaelBranch W B p = true := by
  apply checkCarmichaelBranch_of_pass
  intro n hn hpass
  rw [restrictedBranch_eq B (Nat.prime_of_mem_primesLE hp).pos] at hn
  obtain ⟨q, s, hmem, hq, hs, rfl⟩ := carmichael_branch_mem_triplePairs hp hB hpow hn
  exact h q s hmem hq hs hpass

end PseudoPrime.PrimeTest.MillerRabin.AGP
