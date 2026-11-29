/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.PrimeIndexing
import PseudoPrime.NumberTheory.PrimorialCertificates

/-!
# Auxiliary primes from product bounds

A product of distinct primes larger than a positive integer forces one of
its factors to be a nondivisor. A short primorial certificate fixes a cap.
-/

namespace PseudoPrime.NumberTheory

/-- If the product of the prime set `S` exceeds the positive integer `D`,
some prime in `S` fails to divide `D`. Otherwise `S` would be contained in
`D.primeFactors` and its product would divide `D`. -/
public theorem exists_prime_not_dvd_of_prod_lt {S : Finset ℕ} {D : ℕ} (hD : 0 < D)
    (hprime : ∀ p ∈ S, p.Prime) (hprod : D < S.prod id) : ∃ p ∈ S, ¬p ∣ D := by
  refine Classical.byContradiction fun hex ↦ ?_
  have hsub : S ⊆ D.primeFactors := fun p hp ↦
    Nat.mem_primeFactors.mpr
      ⟨hprime p hp, Classical.byContradiction (fun h ↦ hex ⟨p, hp, h⟩), hD.ne'⟩
  exact
    hprod.not_ge
      (Nat.le_of_dvd hD
        ((Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd D)))

/-- An injective prime sequence with initial product larger than `D > 0`
contains a nondivisor of `D` before index `k`. Taking the image of the
initial index range lets the finite prime set lemma use the same product. -/
public theorem exists_index_not_dvd_of_prod_lt {f : ℕ → ℕ} {D k : ℕ} (hD : 0 < D)
    (hf : Function.Injective f) (hprime : ∀ i, (f i).Prime) (hprod : D < (Finset.range k).prod f) :
    ∃ i < k, ¬f i ∣ D := by
  have hS : D < ((Finset.range k).image f).prod id :=
    (Finset.prod_image (f := (id : ℕ → ℕ)) hf.injOn).symm ▸ hprod
  have hpS : ∀ p ∈ (Finset.range k).image f, p.Prime := fun p hp ↦
    match Finset.mem_image.mp hp with
    | ⟨i, _, he⟩ => he ▸ hprime i
  obtain ⟨p, hp, hnd⟩ := exists_prime_not_dvd_of_prod_lt hD hpS hS
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  exact ⟨i, Finset.mem_range.mp hi, hnd⟩

/-- Any positive integer below `2 ^ 64` has a prime nondivisor at most `53`.
The certified 16-factor primorial exceeds the input, and the largest
prime in that product is `53`. -/
public theorem exists_prime_le_53_not_dvd {D : ℕ} (hD : 0 < D) (hmax : D < 2 ^ 64) :
    ∃ p ≤ 53, p.Prime ∧ ¬p ∣ D := by
  have hmono : StrictMono primeByIndex := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hprod : D < primePrimorialCount 16 :=
    hmax.trans (primePrimorialCount_cumulative_16.symm ▸ (by decide))
  obtain ⟨i, hi, hnd⟩ :=
    exists_index_not_dvd_of_prod_lt hD hmono.injective Nat.prime_nth_prime hprod
  exact
    ⟨primeByIndex i, primeByIndex_at_15 ▸ hmono.monotone (Nat.le_of_lt_succ hi),
      Nat.prime_nth_prime i, hnd⟩

end PseudoPrime.NumberTheory
