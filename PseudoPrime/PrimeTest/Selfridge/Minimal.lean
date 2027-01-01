/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.Prime.Factorial
public import PseudoPrime.PrimeTest.Selfridge.Restricted

/-!
# Minimality of the factor-detecting Selfridge candidates

For each prime p at least five, the odd nonsquare p * (p + (p - 1)!) first stops
at p. Every smaller odd candidate sees a coprime square modulo its magnitude.
Together with the examples for nine and fifteen, this identifies the least fixed
subset preserving all classical first stops. The executable tests do not import
this converse or evaluate the factorial.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest

/-- If p is prime and does not divide f, the factor p occurs only once in p * (p + f).
A square root would itself be divisible by p, forcing p to divide p + f as well. -/
private theorem prime_mul_add_nonsquare {p f : ℕ} (hp : p.Prime) (hf : ¬p ∣ f) :
    ¬IsSquare (p * (p + f)) := by
  rintro ⟨x, hx⟩
  have hd : p ∣ x * x := hx ▸ dvd_mul_right p (p + f)
  obtain ⟨y, hy⟩ := (hp.dvd_mul.mp hd).elim id id
  have he : p + f = y * x :=
    Nat.eq_of_mul_eq_mul_left hp.pos (hx.trans (by rw [← Nat.mul_assoc p y, ← hy]))
  apply hf
  apply (Nat.dvd_add_right (dvd_refl p)).mp
  rw [he, hy]
  exact dvd_mul_of_dvd_right (dvd_mul_right p y) y

/-- At an odd divisor i of f below the prime p, reciprocity gives the symbol of
p * (p + f) modulo i. This is a coprime square, so the search passes i. -/
private theorem earlier_symbol_one {p f i : ℕ} (hp : p.Prime) (hn : Odd (p * (p + f))) (hi : Odd i)
    (hlt : i < p) (hf : i ∣ f) : jacobiSym (selfridgeD i) (p * (p + f)) = 1 := by
  have hm := ((Nat.modEq_zero_iff_dvd.mpr hf).add_left p).mul_left p
  rw [Nat.add_zero] at hm
  have he : ((p * (p + f) : ℕ) : ℤ) % (i : ℤ) = (p : ℤ) ^ 2 % (i : ℤ) := by
    rw [sq, ← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod]
    exact congrArg (fun u : ℕ ↦ (u : ℤ)) hm
  rw [jacobi_selfridgeD hi hn, jacobiSym.mod_left' he]
  apply jacobiSym.sq_one'
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_natCast]
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi.pos hlt)).gcd_eq_one

/-- For odd n greater than its prime factor p, the classical candidate p is a proper-factor
stop. Reciprocity gives the symbol at denominator p, which is zero. -/
private theorem prime_factor_stop {p n : ℕ} (h5 : 5 ≤ p) (ho : Odd p) (hn : Odd n) (hlt : p < n)
    (hd : p ∣ n) : p ∈ FirstStopNeOneSet isClassicalCandidate n := by
  refine ⟨⟨h5, ho⟩, Nat.not_dvd_of_pos_of_lt ho.pos hlt, ?_⟩
  have hz : jacobiSym n p = 0 := by
    apply jacobiSym.eq_zero_iff.mpr
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_natCast, Nat.gcd_eq_right_iff_dvd.mpr hd]
    exact ⟨ho.pos.ne', (Nat.lt_of_lt_of_le (by decide : 1 < 5) h5).ne'⟩
  rw [jacobi_selfridgeD ho hn, hz]
  decide

/-- For each odd prime p at least five there is an odd nonsquare whose first classical
stop is p. Taking f = (p - 1)! makes every smaller candidate divide f but excludes p. -/
private theorem prime_occurs_first {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : 5 ≤ p) :
    ∃ n, Odd n ∧ ¬IsSquare n ∧ IsLeast (FirstStopNeOneSet isClassicalCandidate n) p := by
  let f := (p - 1).factorial
  have hf : ¬p ∣ f := fun h ↦
    Nat.not_le_of_lt (Nat.sub_lt hp.pos Nat.zero_lt_one) (hp.dvd_factorial.mp h)
  have he : Even f :=
    even_iff_two_dvd.mpr
      (Nat.dvd_factorial (by decide)
        (Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (by decide : 2 < 5) h5)))
  have hn := ho.mul (ho.add_even he)
  have hl : p < p * (p + f) := by
    simpa only [Nat.mul_one] using
      Nat.mul_lt_mul_of_pos_left (hp.one_lt.trans_le (Nat.le_add_right p f)) hp.pos
  refine
    ⟨_, hn, prime_mul_add_nonsquare hp hf, prime_factor_stop h5 ho hn hl (dvd_mul_right _ _), ?_⟩
  intro i hi
  exact
    Nat.le_of_not_gt fun hlt ↦
      hi.2.2
        (earlier_symbol_one hp hn hi.1.2 hlt
          (Nat.dvd_factorial hi.1.2.pos (Nat.le_sub_one_of_lt hlt)))

/-- A computed classical stop at an odd nonsquare is the least stop of its mathematical
set. The finite reference scan supplies the two exceptional composite examples. -/
private theorem least_of_bounded_stop {m n : ℕ} (hn : Odd n) (hns : ¬IsSquare n)
    (h : boundedStop classicalCandidate n = some m) :
    IsLeast (FirstStopNeOneSet isClassicalCandidate n) m := by
  obtain ⟨i, hi, _, _, hc, _⟩ := three_bounded_stops hn hns
  exact (Option.some.inj (hi.symm.trans h)) ▸ hc

/-- The possible first stops over all odd nonsquares are exactly the primes at least
five, nine and fifteen. The forward direction uses the composite classification.
The converse constructs a witness for each prime and uses 39 and 179 for the exceptions. -/
theorem firstStop_iff_primeOrExceptional (m : ℕ) :
    (∃ n, Odd n ∧ ¬IsSquare n ∧ IsLeast (FirstStopNeOneSet isClassicalCandidate n) m) ↔
      isPrimeOrExceptional m := by
  constructor
  · rintro ⟨n, hn, hns, hm⟩
    obtain ⟨i, _, hc, _, hr⟩ := common_stop_lt_three_mul hn hns
    exact (hc.unique hm) ▸ hr.1.1
  rintro ⟨⟨h5, ho⟩, hp | rfl | rfl⟩
  · exact prime_occurs_first hp ho h5
  · have hs : ¬IsSquare 39 := by decide +kernel
    exact ⟨39, by decide, hs, least_of_bounded_stop (by decide) hs first_nine_required.1⟩
  have hs : ¬IsSquare 179 := by decide +kernel
  exact ⟨179, by decide, hs, least_of_bounded_stop (by decide) hs first_fifteen_required.1⟩

/-- A fixed subset C of classical magnitudes preserves the least factor-detecting stop
on every odd nonsquare exactly when C contains the reduced set. Necessity uses one
input per magnitude. Sufficiency follows by restricting the classical lower bound. -/
theorem firstStop_preserved_iff {C : ℕ → Prop} (hc : ∀ i, C i → isClassicalCandidate i) :
    (∀ n,
        Odd n →
          ¬IsSquare n →
          ∃ m,
            IsLeast (FirstStopNeOneSet isClassicalCandidate n) m ∧
              IsLeast (FirstStopNeOneSet C n) m) ↔
      ∀ i, isPrimeOrExceptional i → C i := by
  constructor
  · intro hall i hi
    obtain ⟨n, hn, hns, hs⟩ := (firstStop_iff_primeOrExceptional i).mpr hi
    obtain ⟨m, hm, hC⟩ := hall n hn hns
    exact (hm.unique hs) ▸ hC.1.1
  intro h n hn hns
  obtain ⟨m, _, hm, _, hr⟩ := common_stop_lt_three_mul hn hns
  exact ⟨m, hm, ⟨h m hr.1.1, hm.1.2⟩, fun i hi ↦ hm.2 ⟨hc i hi.1, hi.2⟩⟩

end PseudoPrime.PrimeTest
