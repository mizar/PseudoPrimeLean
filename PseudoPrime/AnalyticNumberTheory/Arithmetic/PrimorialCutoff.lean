/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.AnalyticNumberTheory.Arithmetic.ElementaryOmegaFiniteBridge
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimorialEnvelope
import PseudoPrime.NumberTheory.PrimeProductNondivisor
import PseudoPrime.NumberTheory.PrimorialCertificates

/-!
# Discrete cutoffs from odd primorials

The odd primorial bounds the number of prime factors of an odd input.
Its initial product also supplies odd auxiliary primes below an integer cap.
-/

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- The odd primorial is nondecreasing because each successive factor is
a positive prime. This permits a cutoff at any given number of factors. -/
public theorem oddPrimorial_mono : Monotone oddPrimorial :=
  monotone_nat_of_le_succ fun k ↦
    (oddPrimorial_succ k).symm ▸ Nat.le_mul_of_pos_right _ (oddPrime_prime k).pos

/-- An odd integer below the product of the first `k+1` odd primes has at
most `k` distinct prime factors. Monotonicity would otherwise put the product
at or below the input via the odd primorial lower envelope. -/
public theorem card_primeFactors_le_of_lt_oddPrimorial {n k : ℕ} (hn : Odd n)
    (hcap : n < oddPrimorial (k + 1)) : n.primeFactors.card ≤ k :=
  Nat.le_of_not_gt fun h ↦
    hcap.not_ge
      ((oddPrimorial_mono (Nat.succ_le_of_lt h)).trans (oddPrimorial_le_of_card_primeFactors hn))

/-- Any positive integer below `2 ^ 64` has an odd prime nondivisor at most
`59`. The 17-factor primorial certificate gives the product of the first
16 odd primes after the factor `2` is removed. -/
public theorem exists_odd_prime_le_59_not_dvd {D : ℕ} (hD : 0 < D) (hmax : D < 2 ^ 64) :
    ∃ p ≤ 59, p.Prime ∧ Odd p ∧ ¬p ∣ D := by
  have hcert :=
    (primorialCount_succ_eq_two_mul_odd 16).symm.trans
      NumberTheory.primePrimorialCount_cumulative_17
  have hnum : 2 * (2 ^ 64 : ℕ) < 1922760350154212639070 := by decide
  have hscaled : 2 * 2 ^ 64 < 2 * oddPrimorial 16 := hcert.symm ▸ hnum
  have hprod : 2 ^ 64 < oddPrimorial 16 := Nat.lt_of_mul_lt_mul_left hscaled
  obtain ⟨i, hi, hnd⟩ :=
    NumberTheory.exists_index_not_dvd_of_prod_lt hD oddPrime_strictMono.injective oddPrime_prime
      (hmax.trans hprod)
  have hcap : oddPrime 15 = 59 := NumberTheory.primeByIndex_at_16
  exact
    ⟨oddPrime i, hcap ▸ oddPrime_strictMono.monotone (Nat.le_of_lt_succ hi), oddPrime_prime i,
      oddPrime_odd i, hnd⟩

end PseudoPrime.AnalyticNumberTheory.Arithmetic
