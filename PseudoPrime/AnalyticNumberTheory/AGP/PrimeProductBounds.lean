/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.SeedModulus
public import PseudoPrime.NumberTheory.PrimeProducts
public import PseudoPrime.NumberTheory.TotientProductBounds

/-! # PrimeProductBounds

Primorial, fixed-factor product, and explicit scale estimates.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/--
Inputs: a natural cutoff `z`.

Claim: the prime product `N_z` lies below the divisor cutoff for `N_z ^ 5`.

Content: the fifth-power cutoff lemma applies because `N_z` is positive.

Proof: combine `primeProductLE_pos` with
`le_reliableProp15DivisorCutoff_fifth_power`.

Role: this gives a canonical prime-supply parameter for the full-divisor
initial-count bridge.
-/
theorem primeProductLE_le_divisorCutoff_fifth_power (z : ℕ) :
    (NumberTheory.PrimeProducts.primeSetLE z).prod id ≤
      reliableProp15DivisorCutoff ((NumberTheory.PrimeProducts.primeSetLE z).prod id ^ 5) := by
  exact
    le_reliableProp15DivisorCutoff_fifth_power ((NumberTheory.PrimeProducts.primeSetLE z).prod id)
      (NumberTheory.PrimeProducts.primeProductLE_pos z)

/--
Purpose: enumerate products of exactly `s` distinct primes at most `z`.

Definition: take the products of all `s`-element subsets of `primeSetLE z`.

Inputs: a prime cutoff `z` and a requested number `s` of prime factors.

Output: a finite set of squarefree divisors of the primorial whose elements
are at most `z ^ s`.

Role: this is the fixed-prime-factor divisor family used in reliable §2.
-/
def fixedPrimeFactorProducts (z s : ℕ) : Finset ℕ :=
  (NumberTheory.PrimeProducts.primeSetLE z).powersetCard s |>.image (fun U ↦ U.prod id)

/--
Inputs: a prime cutoff `z` and a factor count `s`.

Claim: `fixedPrimeFactorProducts z s` has exactly `choose (π(z), s)` elements.

Content: distinct subsets give distinct products by unique factorization.

Proof: specialize the prime-set product count and identify the size of the prime set.

Role: this is the binomial divisor count in the first reliable §2 construction.
-/
theorem fixedPrimeFactorProducts_card (z s : ℕ) :
    (fixedPrimeFactorProducts z s).card = Nat.choose (Nat.primeCounting z) s := by
  rw [← NumberTheory.PrimeProducts.primeSetLE_card]
  exact
    NumberTheory.PrimeProducts.fixedPrimeFactorProductsOf_card _ s
      (fun _ hp => (Finset.mem_filter.mp hp).2)

/--
Inputs: a prime cutoff `z` and a factor count `s`.

Claim: the number of fixed-factor prime products is at least
$(\pi(z)+1-s)^s/s!$.

Content: the lower bound is the standard binomial estimate used to quantify
the divisor supply in reliable §2.

Proof: rewrite the exact cardinality as a binomial coefficient and apply
`Nat.pow_le_choose` over the reals.

Role: this exposes the explicit lower estimate needed for choosing the initial
prime-product parameters.
-/
theorem fixedPrimeFactorProducts_card_lower_bound (z s : ℕ) :
    (((Nat.primeCounting z + 1 - s : ℕ) : ℝ) ^ s) / (s.factorial : ℝ) ≤
      ((fixedPrimeFactorProducts z s).card : ℝ) := by
  rw [fixedPrimeFactorProducts_card]
  exact Nat.pow_le_choose (α := ℝ) s (Nat.primeCounting z)

/--
Inputs: a seed-size lower bound `(T + 1) / 2 ≤ P.card` and a factor size
`s` with `4 * s ≤ T + 1`.

Claim: `(T / (4 * s)) ^ s` is at most the fixed-factor product count.

Content: the seed-size hypotheses imply both `2 * s ≤ P.card` and
`T / (4 * s) ≤ P.card / (2 * s)`; the previous binomial estimate then applies.

Role: this carries the first-stage seed parameter directly into the second
stage's divisor count.
-/
theorem fixedPrimeProducts_card_lower_of_seed_count (P : Finset ℕ) (T s : ℕ)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hFactorCount : (T + 1) / 2 ≤ P.card) (hs : 0 < s)
    (hscale : 4 * s ≤ T + 1) :
    ((T : ℝ) / (4 * (s : ℝ))) ^ s ≤
      ((NumberTheory.PrimeProducts.fixedPrimeFactorProductsOf P s).card : ℝ) := by
  have hsmall : 2 * s ≤ P.card := by
    apply le_trans _ hFactorCount
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    exact (show 2 * s * 2 = 4 * s by ring).trans_le hscale
  have hTtoP :=
    NumberTheory.PrimeProducts.fixedFactorRatio_le_of_seedFactorCount P T s hFactorCount hs hscale
  exact
    le_trans hTtoP
      (NumberTheory.PrimeProducts.fixedProducts_card_lower_two_mul P s hprime hs hsmall)

/--
Inputs: a nonzero squarefree modulus `L`, a finite subset of its prime
factors, and a bound for each selected prime.

Claim: every product of exactly `s` selected prime factors belongs to
`restrictedDivisors L y` whenever the `s`-fold size bound is at most `y`.

Content: the subset product divides the squarefree product `L`, while its
size is bounded by multiplying the common prime bound `s` times.

Proof: use divisibility of products over subsets and `prod_le_pow_card`.

Role: this supplies the finite divisor inclusion needed for the second,
modulus-four application of Proposition 1.5.
-/
theorem fixedProducts_subset_restrictedDivisors {L y s B : ℕ} {P : Finset ℕ} (hL : L ≠ 0)
    (hSquarefree : Squarefree L) (hP : P ⊆ L.primeFactors) (hPbound : ∀ p ∈ P, p ≤ B)
    (hcut : B ^ s ≤ y) {d : ℕ}
    (hd : d ∈ NumberTheory.PrimeProducts.fixedPrimeFactorProductsOf P s) :
    d ∈ restrictedDivisors L y := by
  classical
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hd
  have hU' := Finset.mem_powersetCard.mp hU
  apply Finset.mem_filter.mpr
  constructor
  · rw [Nat.mem_divisors]
    constructor
    · calc
        U.prod id ∣ P.prod id := Finset.prod_dvd_prod_of_subset U P id hU'.1
        _ ∣ L.primeFactors.prod id := Finset.prod_dvd_prod_of_subset P L.primeFactors id hP
        _ = L := by
          change (∏ p ∈ L.primeFactors, p) = L
          exact Nat.prod_primeFactors_of_squarefree hSquarefree
    · exact hL
  · calc
      U.prod id ≤ B ^ U.card := Finset.prod_le_pow_card U id B (fun p hp => hPbound p (hU'.1 hp))
      _ = B ^ s := by rw [hU'.2]
      _ ≤ y := hcut

/--
Inputs: a nonzero squarefree modulus, a finite subset of its prime factors,
and a common bound for the selected primes.

Claim: the binomial lower bound for the fixed-size product family also bounds
the cardinality of the corresponding restricted divisors.

Proof: inject the product family into the restricted divisor set, then apply
the binomial estimate for its exact cardinality.

Role: this is the finite counting bridge from the seed prime factors to the
second application of Proposition 1.5.
-/
theorem restrictedDivisors_ge_subset_products {L y s B : ℕ} {P : Finset ℕ} (hL : L ≠ 0)
    (hSquarefree : Squarefree L) (hP : P ⊆ L.primeFactors) (hPprime : ∀ p ∈ P, Nat.Prime p)
    (hPbound : ∀ p ∈ P, p ≤ B) (hcut : B ^ s ≤ y) :
    (((P.card + 1 - s : ℕ) : ℝ) ^ s) / (s.factorial : ℝ) ≤ ((restrictedDivisors L y).card : ℝ) := by
  have hcard :
    (NumberTheory.PrimeProducts.fixedPrimeFactorProductsOf P s).card ≤
      (restrictedDivisors L y).card := by
    apply Finset.card_le_card
    intro d hd
    exact fixedProducts_subset_restrictedDivisors hL hSquarefree hP hPbound hcut hd
  have hlower :
    (((P.card + 1 - s : ℕ) : ℝ) ^ s) / (s.factorial : ℝ) ≤
      ((NumberTheory.PrimeProducts.fixedPrimeFactorProductsOf P s).card : ℝ) :=
    NumberTheory.PrimeProducts.fixedPrimeFactorProductsOf_card_lower_bound P s hPprime
  exact le_trans hlower (Nat.cast_le.mpr hcard)

/--
Inputs: a nonzero squarefree modulus L, a common bound for its prime
factors, and a cutoff containing every product of s bounded factors.

Claim: the binomial lower bound formed from the number of prime factors of L
is a lower bound for the restricted divisors of L.

Proof: specialize the finite-prime-set divisor bridge to all prime factors of
L, deriving their primality and size bound from prime-factor membership.

Role: this is the direct divisor-count interface for the second Proposition
1.5 application to the seed-tail product.
-/
theorem restrictedDivisors_ge_factor_products {L y s B : ℕ} (hL : L ≠ 0)
    (hSquarefree : Squarefree L) (hFactorBound : ∀ r, r ∣ L → Nat.Prime r → r ≤ B)
    (hcut : B ^ s ≤ y) :
    (((L.primeFactors.card + 1 - s : ℕ) : ℝ) ^ s) / (s.factorial : ℝ) ≤
      ((restrictedDivisors L y).card : ℝ) := by
  have hPsubset : L.primeFactors ⊆ L.primeFactors := by
    intro p hp
    exact hp
  have hPprime : ∀ p ∈ L.primeFactors, Nat.Prime p := by
    intro p hp
    exact (Nat.mem_primeFactors.mp hp).1
  have hPbound : ∀ p ∈ L.primeFactors, p ≤ B := by
    intro p hp
    have hpFactors := Nat.mem_primeFactors.mp hp
    exact hFactorBound p hpFactors.2.1 hpFactors.1
  exact restrictedDivisors_ge_subset_products hL hSquarefree hPsubset hPprime hPbound hcut

/--
Inputs: a prime cutoff `z`, a factor count `s`, and a member of
`fixedPrimeFactorProducts z s`.

Claim: the represented product is at most `z ^ s`.

Proof: each factor is at most `z`, and the indexing subset has cardinality `s`.

Role: this records the direct size estimate for each fixed-factor divisor.
-/
theorem fixedPrimeFactorProducts_le_primePower {z s d : ℕ} (hd : d ∈ fixedPrimeFactorProducts z s) :
    d ≤ z ^ s := by
  classical
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hd
  have hU' := Finset.mem_powersetCard.mp hU
  calc
    U.prod id ≤ z ^ U.card := by
      apply Finset.prod_le_pow_card
      intro p hp
      have hpMem := hU'.1 hp
      have hpRange := (Finset.mem_filter.mp hpMem).1
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hpRange)
    _ = z ^ s := by rw [hU'.2]

/--
Inputs: a cutoff `z`, a factor count `s`, and a divisor cutoff containing the
primorial `∏_{p ≤ z} p`.

Claim: every fixed-size prime product below `z` is a divisor in the restricted
divisor family of the primorial.

Content: its factors form a subset of the primorial's prime factors, so the
product divides the primorial and is no larger than it.

Proof: bound the product by a power using the cardinality of its indexing set,
then use divisibility of products over subsets.

Role: this embeds the binomial family into the divisor count of Proposition 1.5.
-/
theorem fixedProducts_subset_primorial_divisors {z s x : ℕ}
    (hcut : (NumberTheory.PrimeProducts.primeSetLE z).prod id ≤ reliableProp15DivisorCutoff x) :
    fixedPrimeFactorProducts z s ⊆
      restrictedDivisors ((NumberTheory.PrimeProducts.primeSetLE z).prod id)
        (reliableProp15DivisorCutoff x) := by
  classical
  intro d hd
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hd
  have hU' := Finset.mem_powersetCard.mp hU
  have hdiv : U.prod id ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id :=
    Finset.prod_dvd_prod_of_subset U (NumberTheory.PrimeProducts.primeSetLE z) id hU'.1
  have hNpos : 0 < (NumberTheory.PrimeProducts.primeSetLE z).prod id :=
    NumberTheory.PrimeProducts.primeProductLE_pos z
  exact (mem_restrictedDivisors hNpos.ne').mpr ⟨hdiv, (Nat.le_of_dvd hNpos hdiv).trans hcut⟩

/--
Inputs: a prime cutoff `z`, a factor count `s`, and a Proposition 1.5 cutoff
that contains the primorial.

Claim: the restricted divisors of the primorial include at least
`choose (π(z), s)` elements.

Content: the products of distinct `s`-subsets of primes at most `z` are
distinct, divide the primorial, and lie below the given cutoff.

Proof: embed `fixedPrimeFactorProducts` into `restrictedDivisors`, then compare
finite cardinalities.

Role: this is the discrete fixed-factor-count input needed for the original
reliable §2 parameter choice.
-/
theorem choose_le_restricted_card_of_prime_products {z s x : ℕ}
    (hcut : (NumberTheory.PrimeProducts.primeSetLE z).prod id ≤ reliableProp15DivisorCutoff x) :
    Nat.choose (Nat.primeCounting z) s ≤
      (restrictedDivisors ((NumberTheory.PrimeProducts.primeSetLE z).prod id)
          (reliableProp15DivisorCutoff x)).card := by
  rw [← fixedPrimeFactorProducts_card]
  exact Finset.card_le_card (fixedProducts_subset_primorial_divisors hcut)

/--
Inputs: a natural cutoff `z`.

Claim: the product of all primes at most `z` is at most
`z ^ Nat.primeCounting z`.

Content: each prime factor is at most `z`, and the factor count is exactly
`Nat.primeCounting z`.

Proof: apply the finite product power bound and rewrite the cardinality.

Role: this sharper product estimate is the direct size input for choosing the
initial modulus below the divisor cutoff.
-/
theorem primeProductLE_bound_by_count (z : ℕ) :
    (NumberTheory.PrimeProducts.primeSetLE z).prod id ≤ z ^ Nat.primeCounting z := by
  calc
    (NumberTheory.PrimeProducts.primeSetLE z).prod id ≤
        z ^ (NumberTheory.PrimeProducts.primeSetLE z).card :=
      by
      apply Finset.prod_le_pow_card
      intro p hp
      exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    _ = z ^ Nat.primeCounting z := by rw [NumberTheory.PrimeProducts.primeSetLE_card]

/--
Inputs: a positive natural cutoff `z`.

Claim: the product of all primes at most `z` is at most `z ^ (z + 1)`.

Content: every factor is at most `z`, and there are at most `z + 1` factors.

Proof: bound the finite product by the cutoff raised to the set cardinality,
then compare cardinalities and exponents.

Role: this coarse estimate supplies an elementary size bound for the initial
auxiliary modulus.
-/
theorem primeProductLE_bound {z : ℕ} (hz : 0 < z) :
    (NumberTheory.PrimeProducts.primeSetLE z).prod id ≤ z ^ (z + 1) := by
  refine (primeProductLE_bound_by_count z).trans (Nat.pow_le_pow_right hz ?_)
  rw [← NumberTheory.PrimeProducts.primeSetLE_card]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range (z + 1))

/--
Inputs: a cutoff `z` with `2 ≤ z`.

Claim: the logarithm of the fifth power of the prime product up to `z` is at
most `5 * (z + 1) * log z`.

Content: `primeProductLE_bound` bounds the product by `z ^ (z + 1)`; applying
the increasing logarithm and the natural-power logarithm formula gives the
estimate.

Proof: compare the positive natural products, apply `Real.log_le_log`, then
rewrite the logarithm of each natural power.

Role: this bounds the denominator in the initial divisor-count coefficient
when the prime-supply parameter is the fifth power of the initial modulus.
-/
theorem log_primeProductLE_fifth_power_le {z : ℕ} (hz : 2 ≤ z) :
    Real.log ((((NumberTheory.PrimeProducts.primeSetLE z).prod id : ℕ) ^ 5 : ℕ) : ℝ) ≤
      5 * ((z + 1 : ℕ) : ℝ) * Real.log (z : ℝ) := by
  have hlog :=
    Real.log_le_log
      (Nat.cast_pos.mpr (NumberTheory.PrimeProducts.primeProductLE_pos z) : (0 : ℝ) < _)
      (Nat.cast_le.mpr (primeProductLE_bound (Nat.zero_lt_two.trans_le hz)))
  rw [Nat.cast_pow, Real.log_pow] at hlog
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, mul_assoc]
  exact mul_le_mul_of_nonneg_left hlog (by norm_num only)

/--
Inputs: a natural number `m` with `10 ≤ m`.

Claim: `m ^ 3 ≤ 2 ^ m`.

Content: the induction step bounds the next cube by twice the preceding cube.

Proof: use `m ≥ 10` to compare the cubic increment with the preceding cube,
then lift the inequality through the induction hypothesis.

Role: this elementary growth estimate simplifies the explicit Chebyshev lower
bound at arguments of the form `2 ^ m`.
-/
theorem powTwo_ge_cube {m : ℕ} (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num only
  | succ n hn
    ih =>
    have hn3 : 10 * n ^ 2 ≤ n ^ 3 := by
      calc
        10 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hn
        _ = n ^ 3 := by ring
    have hstep : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      have hnreal : (10 : ℝ) ≤ n := by exact_mod_cast hn
      have hn3real : (10 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by exact_mod_cast hn3
      have hstepReal : ((n + 1) : ℝ) ^ 3 ≤ 2 * (n : ℝ) ^ 3 := by nlinarith only [hnreal, hn3real]
      exact_mod_cast hstepReal
    calc
      (n + 1) ^ 3 ≤ 2 * n ^ 3 := hstep
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by
        rw [pow_succ]; norm_num only [Nat.mul_comm]

/--
Inputs: a natural number `m` with `10 ≤ m`.

Claim: at least `3 * m` primes are at most `2 ^ m`.

Content: specialize `Chebyshev.pi_ge` and use the logarithm identities for
powers of two; the cubic growth estimate absorbs the logarithmic correction.

Proof: bound `2 ^ m` below by `3 * m ^ 2 + m + 1`, and bound
`log (2 ^ m + 1)` above by `(m + 1) * log 2`.

Role: this supplies an exponential lower bound for the initial prime product's
divisor count.
-/
theorem primeCounting_two_pow_lower {m : ℕ} (hm : 10 ≤ m) : 3 * m ≤ Nat.primeCounting (2 ^ m) := by
  have hcube := powTwo_ge_cube hm
  have hlinear : 3 * m ^ 2 + m + 1 ≤ m ^ 3 := by nlinarith only [hm]
  have hsmall : 3 * m ^ 2 + m + 1 ≤ 2 ^ m := le_trans hlinear hcube
  have hpi := Chebyshev.pi_ge (2 ^ m)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num only : (1 : ℝ) < 2)
  have hlogpow : Real.log ((2 ^ m : ℕ) : ℝ) = m * Real.log (2 : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hlogplus : Real.log (((2 ^ m + 1 : ℕ) : ℝ)) ≤ (m + 1) * Real.log (2 : ℝ) := by
    have harg : (2 ^ m + 1 : ℕ) ≤ 2 ^ (m + 1) := by
      rw [pow_succ, mul_two]
      exact Nat.add_le_add_left (Nat.one_le_pow _ _ Nat.zero_lt_two) _
    have hpos : (0 : ℝ) < ((2 ^ m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.zero_lt_succ (2 ^ m)
    have hlogarg : Real.log (((2 ^ m + 1 : ℕ) : ℝ)) ≤ Real.log ((2 ^ (m + 1) : ℕ) : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast harg)
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlogarg
    push_cast at hlogarg ⊢
    exact hlogarg
  have hsmallR : (3 * m ^ 2 + m + 1 : ℝ) ≤ (2 ^ m : ℕ) := by exact_mod_cast hsmall
  have hmul := mul_le_mul_of_nonneg_right hsmallR (le_of_lt hlog2)
  have hnum :
    (3 * (m : ℝ) ^ 2) * Real.log 2 ≤
      ((2 ^ m : ℕ) : ℝ) * Real.log 2 - Real.log ((2 ^ m + 1 : ℕ) : ℝ) := by
    nlinarith only [hmul, hlogplus]
  have hden : 0 < (m : ℝ) * Real.log 2 := by
    exact mul_pos (Nat.cast_pos.mpr ((by decide : 0 < 10).trans_le hm)) hlog2
  have hpiReal : (3 * (m : ℝ)) ≤ (Nat.primeCounting (2 ^ m) : ℝ) := by
    rw [hlogpow] at hpi
    have hquot :
      (3 * (m : ℝ)) ≤
        (((2 ^ m : ℕ) : ℝ) * Real.log 2 - Real.log ((2 ^ m + 1 : ℕ) : ℝ)) /
          ((m : ℝ) * Real.log 2) := by
      apply (le_div_iff₀ hden).2
      nlinarith only [hnum, hden]
    have hpi' :
      (((2 ^ m : ℕ) : ℝ) * Real.log 2 - Real.log (((2 ^ m + 1 : ℕ) : ℝ))) / ((m : ℝ) * Real.log 2) ≤
        (Nat.primeCounting (2 ^ m) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hpi
    exact le_trans hquot hpi'
  exact_mod_cast hpiReal

/--
Inputs: a positive coefficient `c₀` and real threshold `T`.

Claim: some `m ≥ 10` makes `c₀ * m ^ 4 / (10 * log 2)` exceed `T`.

Proof: choose `m` above the scaled threshold and use `m ≤ m ^ 4`.

Role: this supplies the growth parameter for the initial divisor count.
-/
theorem exists_polynomial_threshold {c₀ : ℝ} (hc₀ : 0 < c₀) (T : ℝ) (x₀ : ℕ) :
    ∃ m : ℕ, 10 ≤ m ∧ x₀ ≤ m ∧ T < c₀ * (m : ℝ) ^ 4 / (10 * Real.log 2) := by
  have hlog : 0 < 10 * Real.log 2 := mul_pos (by norm_num only) (Real.log_pos (by norm_num only))
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((max 10 x₀ : ℕ) : ℝ) (T * (10 * Real.log 2) / c₀))
  have hmin : max 10 x₀ ≤ m := Nat.cast_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hm))
  refine ⟨m, (le_max_left _ _).trans hmin, (le_max_right _ _).trans hmin, (lt_div_iff₀ hlog).2 ?_⟩
  have h := (div_lt_iff₀' hc₀).mp (lt_of_le_of_lt (le_max_right _ _) hm)
  exact
    h.trans_le
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) m))
        hc₀.le)

/--
Inputs: a natural cutoff `z`.

Claim: the product of primes at most `z` is at least `2 ^ π(z)`.

Content: each factor in `primeSetLE z` is a prime and hence at least two.

Proof: compare the product factorwise with the constant product and rewrite
the cardinality as `Nat.primeCounting z`.

Role: this shows that the initial modulus grows beyond any prescribed lower
cutoff as `z` increases.
-/
theorem primeProductLE_ge_two_pow_primeCounting (z : ℕ) :
    2 ^ Nat.primeCounting z ≤ (NumberTheory.PrimeProducts.primeSetLE z).prod id := by
  have hprod :=
    Finset.prod_le_prod (s := NumberTheory.PrimeProducts.primeSetLE z) (f := fun _ : ℕ => 2) (g :=
      id)
      (by
        intro p hp
        exact (Finset.mem_filter.mp hp).2.two_le)
  rw [Finset.prod_const, NumberTheory.PrimeProducts.primeSetLE_card] at hprod
  exact hprod

/--
Inputs: a primorial cutoff `z ≥ 2` and a natural exponent `J`.

Claim: the logarithm of the `J`th power of the fifth power of the primorial up to `z` is
at most `5 J (z + 1) log z`.

Proof: multiply the existing fifth-power primorial logarithm bound by the nonnegative
coefficient `J`, then rewrite the logarithm of a natural power.

Role: provides the logarithmic estimate for the full-divisor seed modulus `q = N^(5J)`.
-/
theorem log_primorial_fifth_power_pow_le {z J : ℕ} (hz : 2 ≤ z) :
    Real.log (((((NumberTheory.PrimeProducts.primeSetLE z).prod id : ℕ) ^ 5) ^ J : ℕ) : ℝ) ≤
      5 * (J : ℝ) * ((z + 1 : ℕ) : ℝ) * Real.log (z : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow]
  refine
    (mul_le_mul_of_nonneg_left (log_primeProductLE_fifth_power_le hz) (Nat.cast_nonneg J)).trans_eq
      ?_
  ring

/--
Inputs: a seed exponent `u ≥ 1` and a natural power `J`.

Claim: for the primorial cutoff `z = 2 ^ u`, the logarithm of its fifth-power `J`th power
is at most `10 J 2 ^ u u log 2`.

Proof: apply the general primorial estimate, use `2 ^ u + 1 ≤ 2 * 2 ^ u`, and evaluate
`log (2 ^ u)`.

Role: gives the explicit logarithmic upper bound for the seed modulus in the P2 comparison.
-/
theorem log_primorial_fifth_power_pow_two_le {u J : ℕ} (hu : 1 ≤ u) :
    Real.log (((((NumberTheory.PrimeProducts.primeSetLE (2 ^ u)).prod id : ℕ) ^ 5) ^ J : ℕ) : ℝ) ≤
      10 * (J : ℝ) * ((2 ^ u : ℕ) : ℝ) * (u : ℝ) * Real.log (2 : ℝ) := by
  have hz : 2 ≤ 2 ^ u := Nat.le_self_pow (Nat.ne_of_gt hu) 2
  have hs : 2 ^ u + 1 ≤ 2 * 2 ^ u := by
    rw [two_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ Nat.zero_lt_two) _
  have hlog : 0 < Real.log ((2 ^ u : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 ^ u from hz))
  refine (log_primorial_fifth_power_pow_le (J := J) hz).trans ?_
  have hle :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs)
      (show (0 : ℝ) ≤ 5 * J from mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_right hle hlog.le).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  ring

/-- For `m ≥ 10`, the number of squarefree divisor choices at `2 ^ m` dominates
the cube of the cutoff by the explicit prime count. -/
theorem cube_le_dyadic_divisor_count {m : ℕ} (hm : 10 ≤ m) :
    (2 ^ m) ^ 3 ≤ 2 ^ Nat.primeCounting (2 ^ m) := by
  rw [← pow_mul, Nat.mul_comm m]
  exact Nat.pow_le_pow_right Nat.zero_lt_two (primeCounting_two_pow_lower hm)

/-- At a dyadic cutoff of exponent at least ten the primorial is at least the
cube of the cutoff. Each prime contributes a factor of at least two. -/
theorem cube_le_dyadic_primorial {m z : ℕ} (hm : 10 ≤ m) (hz : z = 2 ^ m) :
    z ^ 3 ≤ (NumberTheory.PrimeProducts.primeSetLE z).prod id := by
  subst z
  exact (cube_le_dyadic_divisor_count hm).trans (primeProductLE_ge_two_pow_primeCounting _)

/-- A positive logarithm bounded by `D * z` and at least `z ^ 3` choices give
a count of at least `c * z ^ 2 / D`. Cancel the common positive cutoff. -/
private theorem cubic_count_ratio {c z L D B : ℝ} (hc : 0 < c) (hz : 0 < z) (hl : 0 < L)
    (hu : L ≤ D * z) (hb : z ^ 3 ≤ B) : c * z ^ 2 / D ≤ c / L * B := by
  have h := div_le_div_of_nonneg_left hc.le hl hu
  refine le_trans ?_ (mul_le_mul h hb (pow_nonneg hz.le 3) (div_pos hc hl).le)
  rw [div_mul_eq_mul_div, pow_succ z 2, ← mul_assoc, mul_div_mul_right _ _ hz.ne']

/-- For `m ≥ 10`, positive `c₀` and positive `J`, the modulus-one coefficient
at the primorial raised to `5J`, multiplied by the full divisor count, is at
least `c₀ * 2^(2m) / (10 J m log 2)`. The logarithm costs one power of the
cutoff while the divisor count supplies three. Used for both P2 seed estimates. -/
theorem primeProductLE_count_lower_of_two_pow {c₀ : ℝ} (hc₀ : 0 < c₀) {m J : ℕ} (hm : 10 ≤ m)
    (hJ : 0 < J) :
    c₀ * ((2 ^ m : ℕ) : ℝ) ^ 2 / (10 * (J : ℝ) * (m : ℝ) * Real.log 2) ≤
      reliableProp15Coefficient c₀ 1
          ((((NumberTheory.PrimeProducts.primeSetLE (2 ^ m)).prod id : ℕ) ^ 5) ^ J) *
        ((2 ^ Nat.primeCounting (2 ^ m) : ℕ) : ℝ) := by
  let z := 2 ^ m
  let N := (NumberTheory.PrimeProducts.primeSetLE z).prod id
  have hmpos := (by decide : 0 < 10).trans_le hm
  have hz : 1 < z := Nat.one_lt_pow hmpos.ne' Nat.one_lt_two
  have hN : 1 < N :=
    hz.trans_le
      ((Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) z).trans (cube_le_dyadic_primorial hm rfl))
  have hx := Nat.one_lt_pow hJ.ne' (Nat.one_lt_pow (by decide : (5 : ℕ) ≠ 0) hN)
  simp only [reliableProp15Coefficient, Nat.totient_one, Nat.cast_one, one_mul]
  refine
    cubic_count_ratio hc₀ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hz))
      (Real.log_pos (by exact_mod_cast hx)) ?_ (by exact_mod_cast cube_le_dyadic_divisor_count hm)
  exact (log_primorial_fifth_power_pow_two_le (J := J) hmpos).trans_eq (by ring)

/-- The floor used in seed selection is strictly below the full divisor count
estimate. Its argument is positive and half the lower bound at exponent `J`. -/
theorem primorial_floor_lt_count {c₀ : ℝ} (hc₀ : 0 < c₀) {m J : ℕ} (hm : 10 ≤ m) (hJ : 0 < J) :
    (⌊c₀ * (2 ^ m : ℝ) ^ 2 / (20 * (J : ℝ) * (m : ℝ) * Real.log 2)⌋₊ : ℝ) <
      reliableProp15Coefficient c₀ 1
          (((NumberTheory.PrimeProducts.primeSetLE (2 ^ m)).prod id ^ 5) ^ J) *
        ((2 ^ Nat.primeCounting (2 ^ m) : ℕ) : ℝ) := by
  have hmpos := (by decide : 0 < 10).trans_le hm
  have hden : 0 < 10 * (J : ℝ) * (m : ℝ) * Real.log 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num only) (Nat.cast_pos.mpr hJ)) (Nat.cast_pos.mpr hmpos))
      (Real.log_pos one_lt_two)
  have hn := mul_pos hc₀ (sq_pos_of_pos (pow_pos (by norm_num only : (0 : ℝ) < 2) m))
  have hd : 10 * (J : ℝ) * (m : ℝ) * Real.log 2 < 20 * (J : ℝ) * (m : ℝ) * Real.log 2 := by
    linarith only [hden]
  have h := primeProductLE_count_lower_of_two_pow hc₀ hm hJ
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact
    (Nat.floor_le (div_pos hn (hden.trans hd)).le).trans_lt
      ((div_lt_div_of_pos_left hn hden hd).trans_le h)

/-- For a dyadic cutoff with exponent at least ten, the polynomial growth
threshold fits below the divisor count estimate at power one. -/
private theorem polynomial_le_dyadic_count {c₀ : ℝ} (hc₀ : 0 < c₀) {m : ℕ} (hm : 10 ≤ m) :
    c₀ * (m : ℝ) ^ 4 / (10 * Real.log 2) ≤
      reliableProp15Coefficient c₀ 1 ((NumberTheory.PrimeProducts.primeSetLE (2 ^ m)).prod id ^ 5) *
        ((2 ^ Nat.primeCounting (2 ^ m) : ℕ) : ℝ) := by
  have hmpos := (by decide : 0 < 10).trans_le hm
  have hc := primeProductLE_count_lower_of_two_pow hc₀ hm (Nat.zero_lt_one)
  rw [Nat.cast_one, mul_one, pow_one] at hc
  have hpow : (m : ℝ) ^ 5 ≤ ((2 ^ m : ℕ) : ℝ) ^ 2 := by
    have h :=
      (Nat.pow_le_pow_right hmpos (by decide : 5 ≤ 3 * 2)).trans
        ((pow_mul m 3 2).trans_le (Nat.pow_le_pow_left (powTwo_ge_cube hm) 2))
    exact_mod_cast h
  refine le_trans ?_ hc
  rw [mul_right_comm (10 : ℝ) (m : ℝ), div_mul_eq_div_div _ _ (m : ℝ),
    le_div_iff₀ (Nat.cast_pos.mpr hmpos), div_mul_eq_mul_div, mul_assoc, ← pow_succ]
  exact
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc₀.le)
      (mul_nonneg (by norm_num only) (Real.log_nonneg one_le_two))

/--
Inputs: a positive initial-count coefficient and a natural threshold.

Claim: for some cutoff `z`, the coefficient at `x = (∏_{p ≤ z} p) ^ 5`
times the full divisor count exceeds the threshold.

Content: set `z = 2 ^ m`; Chebyshev gives at least `3 * m` prime factors,
while the product logarithm is bounded by `5 * (z + 1) * log z`.

Proof: combine the explicit prime-count lower bound, the product-log bound,
and polynomial growth in `m`.

Role: this makes the initial auxiliary-modulus cutoff and divisor threshold
simultaneously attainable, assuming the uniform Proposition 1.5 count.
-/
theorem exists_primeProductLE_initial_count {c₀ : ℝ} (hc₀ : 0 < c₀) (T x₀ : ℕ) :
    ∃ z : ℕ,
      2 ≤ z ∧
        x₀ ≤ ((NumberTheory.PrimeProducts.primeSetLE z).prod id : ℕ) ^ 5 ∧
        (T : ℝ) <
          reliableProp15Coefficient c₀ 1
              (((NumberTheory.PrimeProducts.primeSetLE z).prod id : ℕ) ^ 5) *
            ((2 ^ Nat.primeCounting z : ℕ) : ℝ) := by
  obtain ⟨m, hm, hmx, ht⟩ := exists_polynomial_threshold hc₀ T x₀
  have hz : 2 ≤ 2 ^ m := Nat.le_self_pow ((by decide : 0 < 10).trans_le hm).ne' 2
  refine ⟨2 ^ m, hz, ?_, ht.trans_le (polynomial_le_dyadic_count hc₀ hm)⟩
  have hzm := (Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) m).trans (powTwo_ge_cube hm)
  have hzN :=
    (Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) (2 ^ m)).trans (cube_le_dyadic_primorial hm rfl)
  exact hmx.trans (hzm.trans (hzN.trans (Nat.le_self_pow (by decide : (5 : ℕ) ≠ 0) _)))

/-- If `a * m ≥ 4` and the cutoff dominates the cube of the positive exponent,
the quadratic seed scale is at least `4 * z * m`. -/
private theorem quadratic_scale_lower {a z m : ℝ} (ha : 0 < a) (hm : 0 < m) (hz : m ^ 3 ≤ z)
    (h4 : 4 ≤ a * m) : 4 * z * m ≤ a * z ^ 2 / m := by
  have h₁ := mul_le_mul_of_nonneg_right h4 (sq_nonneg m)
  have h₂ := mul_le_mul_of_nonneg_left hz ha.le
  have h₃ : 4 * m ^ 2 ≤ a * z := by linarith only [h₁, h₂]
  rw [le_div_iff₀ hm]
  exact
    (show 4 * z * m * m = 4 * m ^ 2 * z by ring).trans_le
      ((mul_le_mul_of_nonneg_right h₃ ((pow_pos hm 3).le.trans hz)).trans_eq (by ring))

/-- A scale below the square of a positive cutoff leaves its rounded successor
at most that square. Raise to power four and enlarge the exponent to fifteen. -/
private theorem seed_floor_power {z : ℕ} {A : ℝ} (hz : 0 < z) (hA : 0 ≤ A) (hu : A < (z : ℝ) ^ 2) :
    (⌊A⌋₊ + 1) ^ 4 ≤ z ^ 15 := by
  have ht : ⌊A⌋₊ < z ^ 2 := (Nat.floor_lt hA).mpr (by exact_mod_cast hu)
  exact
    (Nat.pow_le_pow_left (Nat.succ_le_of_lt ht) 4).trans
      ((pow_mul z 2 4).symm.trans_le (Nat.pow_le_pow_right hz (by decide : 2 * 4 ≤ 15)))

/-- For positive `a`, choose an exponent at least ten and at least `x₀`.
With `z = 2 ^ m`, the floor of `a * z ^ 2 / m` reaches the prescribed minimum
and satisfies both size constraints. Take `m > a` for the strict upper bound
and `a * m ≥ 4` for the lower bound used in the seed construction. -/
theorem exists_primeProductLE_quadratic_seed_scale {a : ℝ} (ha : 0 < a) (M x₀ : ℕ) :
    ∃ m z T : ℕ,
      10 ≤ m ∧
        x₀ ≤ m ∧
        z = 2 ^ m ∧
        T = Nat.floor (a * (z : ℝ) ^ 2 / (m : ℝ)) ∧
        M ≤ T ∧ 4 * z * m ≤ T + 1 ∧ (T + 1) ^ 4 ≤ z ^ 15 := by
  let u := max 10 (max M x₀)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (u : ℝ) (max a (4 / a)))
  have hum : u ≤ m := Nat.cast_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hm))
  have hm10 : 10 ≤ m := (le_max_left _ _).trans hum
  have hmin := (le_max_right _ _).trans hum
  have hmax := lt_of_le_of_lt (le_max_right _ _) hm
  have ham := lt_of_le_of_lt (le_max_left _ _) hmax
  have h4 := (div_lt_iff₀' ha).mp (lt_of_le_of_lt (le_max_right _ _) hmax)
  let z : ℕ := 2 ^ m
  let A := a * (z : ℝ) ^ 2 / (m : ℝ)
  have hmr := ha.trans ham
  have hz : 0 < z := Nat.pow_pos Nat.zero_lt_two
  have hl : 4 * z * m ≤ ⌊A⌋₊ :=
    Nat.le_floor
      (by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        exact quadratic_scale_lower ha hmr (by exact_mod_cast powTwo_ge_cube hm10) h4.le)
  have hs := sq_pos_of_pos (Nat.cast_pos.mpr hz : (0 : ℝ) < _)
  have hu : A < (z : ℝ) ^ 2 :=
    (div_lt_iff₀ hmr).mpr ((mul_lt_mul_of_pos_right ham hs).trans_eq (mul_comm _ _))
  have hmT := (Nat.le_mul_of_pos_left m (Nat.mul_pos (by decide : 0 < 4) hz)).trans hl
  exact
    ⟨m, z, ⌊A⌋₊, hm10, (le_max_right _ _).trans hmin, rfl, rfl,
      (le_max_left _ _).trans (hmin.trans hmT), hl.trans (Nat.le_succ _),
      seed_floor_power hz (div_pos (mul_pos ha hs) hmr).le hu⟩

/-- The explicit threshold 4 times 4^(4R) guarantees that the number of primes
through Rn is at most n/2. It sets the scale for the reciprocal-prime seed tail. -/
def primeTailCountThresholdFor (R : ℕ) (_hR : 0 < R) : ℕ :=
  4 * 4 ^ (4 * R)

/-- The explicit cutoff for the reciprocal-prime tail with multiplier 60. -/
def primeTailCountThreshold : ℕ :=
  primeTailCountThresholdFor 60 (by decide)

/-- The explicit cutoff for the reciprocal-prime tail with multiplier 120. -/
def primeTailCountThreshold120 : ℕ :=
  primeTailCountThresholdFor 120 (by decide)

/-- The explicit cutoff for the reciprocal-prime tail with multiplier 1024. -/
def primeTailCountThreshold1024 : ℕ :=
  primeTailCountThresholdFor 1024 (by decide)

/-- The explicit strong-tail cutoff supplies the lower bound two used by the seed floor. -/
theorem primeTailCountThreshold1024_ge_two : 2 ≤ primeTailCountThreshold1024 := by
  have hp (k : ℕ) : 2 ≤ 4 * 4 ^ k :=
    (by decide : 2 ≤ 4).trans (Nat.le_mul_of_pos_right 4 (Nat.pow_pos (by decide)))
  exact hp (4 * 1024)

end PseudoPrime.AnalyticNumberTheory.AGP
