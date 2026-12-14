/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.ReliableProp15
public import PseudoPrime.NumberTheory.PrimeProducts

/-! # SeedModulus

Carmichael and prime-tail auxiliary-modulus constructions.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- For a finite set of primes, the exponent of their product is exactly the
least common multiple of their predecessors, including the empty product. -/
theorem carmichael_prod_eq_lcm_pred (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p) :
    ArithmeticFunction.carmichael (S.prod id) = S.lcm (fun p ↦ p - 1) := by
  have hpairs : Set.Pairwise S (Nat.Coprime.onFun id) := by
    intro p hp q hq hpq
    change Nat.Coprime p q
    rw [Nat.Prime.coprime_iff_not_dvd (hprime p hp)]
    intro hpq'
    exact hpq ((Nat.prime_dvd_prime_iff_eq (hprime p hp) (hprime q hq)).mp hpq')
  rw [ArithmeticFunction.carmichael_finsetProd hpairs]
  exact Finset.lcm_congr rfl (fun p hp ↦ ArithmeticFunction.carmichael_of_prime (hprime p hp))

/-- For a nonempty seed with predecessors k times the selected divisors, the
Carmichael exponent is k times their lcm. Cancel k from the common multiple
of the predecessors to obtain the exact factor used in the size budget. -/
theorem carmichael_prod_eq_mul_lcm {S : Finset ℕ} (hne : S.Nonempty) {k : ℕ} (hk : 0 < k)
    (d : ℕ → ℕ) (hp : ∀ p ∈ S, Nat.Prime p) (hd : ∀ p ∈ S, p - 1 = k * d p) :
    ArithmeticFunction.carmichael (S.prod id) = k * S.lcm d := by
  rw [carmichael_prod_eq_lcm_pred S hp]
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun p h ↦ (hd p h) ▸ Nat.mul_dvd_mul_left k (Finset.dvd_lcm h)
  · obtain ⟨p, h⟩ := hne
    have hdiv (q : ℕ) (hq : q ∈ S) : k * d q ∣ S.lcm (fun n ↦ n - 1) := hd q hq ▸ Finset.dvd_lcm hq
    obtain ⟨m, hm⟩ := (dvd_mul_right k (d p)).trans (hdiv p h)
    rw [hm]
    exact
      Nat.mul_dvd_mul_left k
        (Finset.lcm_dvd fun q hq ↦ Nat.dvd_of_mul_dvd_mul_left hk (hm ▸ hdiv q hq))

/-- For seed primes drawn from divisors of N at one positive quotient k, recover
a divisor M of N with exact exponent kM by taking the lcm of the used divisors. -/
theorem exists_exact_seed_divisor {S : Finset ℕ} (hne : S.Nonempty) {k N : ℕ} (hk : 0 < k)
    (hp : ∀ p ∈ S, Nat.Prime p) (hs : ∀ p ∈ S, ∃ d, d ∣ N ∧ p = d * k + 1) :
    ∃ M : ℕ, M ∣ N ∧ ArithmeticFunction.carmichael (S.prod id) = k * M := by
  let d (p : ℕ) := (p - 1) / k
  have h (p : ℕ) (hm : p ∈ S) : d p ∣ N ∧ p - 1 = k * d p := by
    obtain ⟨a, ha, he⟩ := hs p hm
    simp only [d, he, Nat.add_sub_cancel, Nat.mul_div_cancel _ hk, Nat.mul_comm k a]
    exact ⟨ha, True.intro⟩
  exact
    ⟨S.lcm d, Finset.lcm_dvd fun p hm ↦ (h p hm).1,
      carmichael_prod_eq_mul_lcm hne hk d hp fun p hm ↦ (h p hm).2⟩

/--
Inputs: a finite set `S` of primes and a natural number `M` divisible by every
predecessor `p - 1` for `p ∈ S`.

Claim: the Carmichael function of the product of `S` divides `M`.

Content: this packages the prime-factor Carmichael formula and the finite LCM
into a single divisibility statement.

Proof: distinct primes are pairwise coprime, so the Carmichael function of the
product is the LCM of the individual values `p - 1`.

Role: this supplies the Carmichael-exponent bound for finite sets of seed
primes.
-/
theorem carmichael_prod_dvd_of_prime_predecessors_dvd (S : Finset ℕ) (M : ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hpred : ∀ p ∈ S, p - 1 ∣ M) :
    ArithmeticFunction.carmichael (S.prod id) ∣ M := by
  rw [carmichael_prod_eq_lcm_pred S hprime]
  exact Finset.lcm_dvd hpred

/--
Inputs: a finite set of distinct primes and one selected prime in that set.

Claim: the predecessor of the selected prime divides the Carmichael function
of the product of the finite set.

Content: the Carmichael function of a pairwise-coprime prime product is the
least common multiple of the prime predecessors.

Proof: rewrite with `ArithmeticFunction.carmichael_finsetProd` and use the
selected term's divisibility into the finite least common multiple.

Role: this gives a lower bound for the Carmichael function of the tail product.
-/
theorem prime_predecessor_dvd_carmichael_prime_product (S : Finset ℕ) (p : ℕ) (hp : p ∈ S)
    (hprime : ∀ q ∈ S, Nat.Prime q) : p - 1 ∣ ArithmeticFunction.carmichael (S.prod id) := by
  rw [carmichael_prod_eq_lcm_pred S hprime]
  exact Finset.dvd_lcm hp

/-- Enlarging a seed prime set preserves its least common multiple with N exactly
when each new prime predecessor divides the old least common multiple. -/
theorem seed_lcm_eq_iff_new_pred_dvd {S T : Finset ℕ} (hST : S ⊆ T) (N : ℕ)
    (hp : ∀ p ∈ T, Nat.Prime p) :
    Nat.lcm (ArithmeticFunction.carmichael (T.prod id)) N =
        Nat.lcm (ArithmeticFunction.carmichael (S.prod id)) N ↔
      ∀ p ∈ T \ S, p - 1 ∣ Nat.lcm (ArithmeticFunction.carmichael (S.prod id)) N := by
  have hs (p : ℕ) (h : p ∈ S) := hp p (hST h)
  have hsmall := ArithmeticFunction.carmichael_dvd (Finset.prod_dvd_prod_of_subset S T id hST)
  constructor
  · intro he p h
    rw [← he]
    exact
      (prime_predecessor_dvd_carmichael_prime_product T p (Finset.mem_sdiff.mp h).1 hp).trans
        (Nat.dvd_lcm_left _ _)
  · intro h
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd _ (Nat.dvd_lcm_right _ _)
      apply carmichael_prod_dvd_of_prime_predecessors_dvd T _ hp
      intro p hT
      by_cases hS : p ∈ S
      · exact
          (prime_predecessor_dvd_carmichael_prime_product S p hS hs).trans (Nat.dvd_lcm_left _ _)
      · exact h p (Finset.mem_sdiff.mpr ⟨hT, hS⟩)
    · exact Nat.lcm_dvd (hsmall.trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _)

/--
Inputs: a finite set `S` of primes, a multiplier `K`, and a modulus `N`, such
that every `p ∈ S` has the form `d * K + 1` for some `d ∣ N`.

Claim: the Carmichael function of the product of `S` divides `K * N`.

Content: this is the auxiliary Carmichael bound obtained from the seed-prime
shape in reliable §2.

Proof: each predecessor divides `K * N`; apply the finite prime-product
Carmichael bound.

Role: this connects the initial progression prime supply to the later
construction of the auxiliary modulus `L`.
-/
theorem carmichael_prod_dvd_of_divisor_form_seed (S : Finset ℕ) (K N : ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hseed : ∀ p ∈ S, ∃ d, d ∣ N ∧ p = d * K + 1) :
    ArithmeticFunction.carmichael (S.prod id) ∣ K * N := by
  apply carmichael_prod_dvd_of_prime_predecessors_dvd S (K * N) hprime
  intro p hp
  obtain ⟨d, hd, hform⟩ := hseed p hp
  exact NumberTheory.PrimeProducts.predecessor_dvd_mul_of_eq_mul_add_one hform hd

/--
Inputs: a finite set `P` of natural numbers, a positive lower bound `T`, and
the pointwise bound `T ≤ p` for every `p ∈ P`.

Claim: the sum of the reciprocals of the elements of `P` is at most
`P.card / T`.

Content: this converts a lower bound on selected primes into the reciprocal-sum
condition in reliable, Proposition 1.5.

Proof: bound each reciprocal by `1 / T` and sum the pointwise inequalities.

Role: this estimate will control the reciprocal sum for the large seed primes
used to build the auxiliary modulus.
-/
theorem reciprocal_sum_le_card_div_of_lower_bound (P : Finset ℕ) (T : ℕ) (hT : 0 < T)
    (hLower : ∀ p ∈ P, T ≤ p) : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ (P.card : ℝ) / T := by
  calc
    (∑ p ∈ P, (p : ℝ)⁻¹) ≤ ∑ p ∈ P, (T : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      have hpPos : 0 < p := lt_of_lt_of_le hT (hLower p hp)
      exact
        (inv_le_inv₀ (by exact_mod_cast hpPos) (by exact_mod_cast hT)).2
          (by exact_mod_cast hLower p hp)
    _ = (P.card : ℝ) * (T : ℝ)⁻¹ := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ = (P.card : ℝ) / T := by rw [div_eq_mul_inv]

/--
Inputs: a finite set `S` of natural numbers, a positive cutoff `T`, and a
bound showing that at most half of `S` is at most `T`.

Claim: the elements of `S` greater than `T` comprise at least half of `S`, and
their reciprocal sum is at most their cardinality divided by `T`.

Content: this selects many large seed primes while controlling their
reciprocal sum; the hypothesis on the small elements is supplied by a prime
counting estimate in the analytic construction.

Proof: partition `S` at `T`, then apply
`reciprocal_sum_le_card_div_of_lower_bound` to the upper part.

Role: this is the finite selection step needed to verify the reciprocal-sum
condition in reliable, Proposition 1.5.
-/
theorem tail_filter_large_card_and_reciprocal_bound (S : Finset ℕ) (T : ℕ) (hT : 0 < T)
    (hsmall : 2 * (S.filter (fun p => p ≤ T)).card ≤ S.card) :
    let P := S.filter (fun p => T < p)
    S.card ≤ 2 * P.card ∧ P.card ≤ S.card ∧ (∑ p ∈ P, (p : ℝ)⁻¹) ≤ (P.card : ℝ) / T := by
  classical
  let P := S.filter (fun p => T < p)
  have hpart : (S.filter (fun p => p ≤ T)).card + P.card = S.card := by
    simpa only [P, not_le] using (Finset.card_filter_add_card_filter_not (s := S) (fun p => p ≤ T))
  rw [two_mul, ← hpart] at hsmall
  have hsmall' := Nat.le_of_add_le_add_left hsmall
  have hcard : S.card ≤ 2 * P.card := by
    rw [← hpart, two_mul]
    exact Nat.add_le_add_right hsmall' _
  have hsubset : P ⊆ S := Finset.filter_subset _ _
  refine ⟨hcard, Finset.card_mono hsubset, ?_⟩
  apply reciprocal_sum_le_card_div_of_lower_bound P T hT
  intro p hp
  exact Nat.le_of_lt ((Finset.mem_filter.mp hp).2)

/-- If each value on a finite set is at least C times the cardinality, the reciprocal
sum is at most 1 / C for positive C. The empty sum is zero. Otherwise sum the common
upper bound and cancel the cardinality. This applies to primes and their predecessors. -/
theorem sum_inv_le_inv_of_card {α : Type*} (P : Finset α) (f : α → ℝ) {C : ℝ} (hC : 0 < C)
    (h : ∀ p ∈ P, C * P.card ≤ f p) : (∑ p ∈ P, (f p)⁻¹) ≤ C⁻¹ := by
  rcases P.eq_empty_or_nonempty with rfl | hp
  · rw [Finset.sum_empty]
    exact inv_nonneg.mpr hC.le
  have hcard : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hp)
  calc
    _ ≤ ∑ _p ∈ P, (C * P.card)⁻¹ :=
      Finset.sum_le_sum fun p hmem => inv_anti₀ (mul_pos hC hcard) (h p hmem)
    _ = C⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv, mul_left_comm, mul_inv_cancel₀ hcard.ne',
        mul_one]

/-- For positive C and T at least C times the size of S, the sum of reciprocals
above T is at most 1 / C. Compare the filtered cardinality with that of S.
No counting estimate is required for this part of the seed selection. -/
theorem tail_filter_reciprocal_sum_le_inverse_cutoff (S : Finset ℕ) (T C : ℕ) (hC : 0 < C)
    (hscale : C * S.card ≤ T) : (∑ p ∈ S.filter (fun p => T < p), (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ := by
  refine sum_inv_le_inv_of_card _ (fun p : ℕ => (p : ℝ)) (Nat.cast_pos.mpr hC) ?_
  intro p hp
  have h := Nat.mul_le_mul_left C (Finset.card_filter_le S (fun q => T < q))
  exact_mod_cast h.trans (hscale.trans (Finset.mem_filter.mp hp).2.le)

/--
Inputs: a finite set `S` of primes and a natural cutoff `T`.

Claim: at most `Nat.primeCounting T` elements of `S` are at most `T`.

Content: this compares a finite subset of primes with the full set counted by
the prime-counting function.

Proof: embed the filtered set into `Nat.primesLE T` and compare cardinalities.

Role: this converts the Chebyshev estimate into the small-side bound required
by the finite reciprocal-sum selection.
-/
theorem prime_filter_card_le_primeCounting (S : Finset ℕ) (T : ℕ) (hprime : ∀ p ∈ S, Nat.Prime p) :
    (S.filter (fun p => p ≤ T)).card ≤ Nat.primeCounting T := by
  have hsubset : S.filter (fun p => p ≤ T) ⊆ Nat.primesLE T := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    simp only [Nat.mem_primesLE]
    exact ⟨hp.2, hprime p hp.1⟩
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact Finset.card_mono hsubset

/--
Inputs: a nonempty finite set of primes, a positive cutoff multiplier `C`, and
the prime-counting estimate at `C * S.card`.

Claim: the primes in `S` greater than `C * S.card` comprise at least half of
`S`, and their reciprocal sum is at most `1 / C`.

Content: this combines the finite tail estimate with the prime-counting bound.

Proof: bound the small part by `Nat.primeCounting`, then use
`tail_filter_reciprocal_sum_le_inverse_cutoff`.

Role: this is the parameterized seed-tail selection theorem.
-/
theorem prime_tail_reciprocal_sum_le_inverse_cutoff (S : Finset ℕ) (C : ℕ) (hC : 0 < C)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hS : 0 < S.card)
    (hcount : 2 * Nat.primeCounting (C * S.card) ≤ S.card) :
    let T := C * S.card
    S.card ≤ 2 * (S.filter (fun p => T < p)).card ∧
      (∑ p ∈ S.filter (fun p => T < p), (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ := by
  let T := C * S.card
  have hT : 0 < T := Nat.mul_pos hC hS
  have hsmallCount := prime_filter_card_le_primeCounting S T hprime
  have hsmall : 2 * (S.filter (fun p => p ≤ T)).card ≤ S.card :=
    Nat.le_trans (Nat.mul_le_mul_left 2 hsmallCount) hcount
  have htail := tail_filter_large_card_and_reciprocal_bound S T hT hsmall
  exact ⟨htail.1, tail_filter_reciprocal_sum_le_inverse_cutoff S T C hC le_rfl⟩

/--
Inputs: an exact seed-set size, the prime-factor description of its cutoff
tail, and the tail cardinality lower bound.

Claim: the tail modulus has at least `floor(t / 2)` distinct prime factors.

Proof: rewrite the tail product's prime factors as the selected tail, convert
the cardinality estimate to `t ≤ 2 * ω(L)`, and apply the real floor bound.

Role: supplies the exponent lower bound for the full-divisor P2 concentration
comparison.
-/
theorem seed_tail_prime_factor_floor_half {S : Finset ℕ} {L t C : ℕ} (hScard : S.card = t)
    (hLprimeFactors : L.primeFactors = S.filter (fun p => C * S.card < p))
    (hTailCard : S.card ≤ 2 * (S.filter (fun p => C * S.card < p)).card) :
    Nat.floor ((t : ℝ) / 2) ≤ L.primeFactors.card := by
  have hNat : t ≤ 2 * L.primeFactors.card := by
    rw [← hScard, hLprimeFactors]
    exact hTailCard
  have hNatReal : (t : ℝ) ≤ 2 * (L.primeFactors.card : ℝ) := by exact_mod_cast hNat
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ zero_lt_two, mul_comm]
  exact hNatReal

/--
Inputs: a nonempty finite set of seed primes in the divisor form, a positive
cutoff multiplier `C`, and the prime-counting estimate at `C * S.card`.

Claim: the product of seed primes above that cutoff is squarefree, has exactly
those primes as factors, has reciprocal sum at most `1 / C`, and has
Carmichael value dividing `K * N`.

Content: this is the arbitrary-cutoff form of the auxiliary-modulus data
theorem.

Proof: restrict the prime and divisor-form hypotheses to the tail and apply
the finite product and reciprocal-sum results.

Role: this connects the improved seed-tail estimate to the AGP auxiliary
modulus.
-/
theorem seed_prime_tail_auxiliary_modulus_data_of_cutoff (S : Finset ℕ) (K N C : ℕ) (hC : 0 < C)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hseed : ∀ p ∈ S, ∃ d, d ∣ N ∧ p = d * K + 1) (hS : 0 < S.card)
    (hcount : 2 * Nat.primeCounting (C * S.card) ≤ S.card) :
    let P := S.filter (fun p => C * S.card < p)
    let L := P.prod id
    Squarefree L ∧
      L.primeFactors = P ∧
      (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (C : ℝ)⁻¹ ∧
      ArithmeticFunction.carmichael L ∣ K * N ∧ S.card ≤ 2 * P.card := by
  classical
  let P := S.filter (fun p => C * S.card < p)
  let L := P.prod id
  have hprimeP : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    exact hprime p (Finset.mem_filter.mp hp).1
  have hseedP : ∀ p ∈ P, ∃ d, d ∣ N ∧ p = d * K + 1 := by
    intro p hp
    exact hseed p (Finset.mem_filter.mp hp).1
  have htail := prime_tail_reciprocal_sum_le_inverse_cutoff S C hC hprime hS hcount
  have hproduct := NumberTheory.PrimeProducts.squarefree_prime_product_primeFactors P hprimeP
  have hlambda := carmichael_prod_dvd_of_divisor_form_seed P K N hprimeP hseedP
  refine ⟨hproduct.1, hproduct.2, ?_, hlambda, htail.1⟩
  rw [hproduct.2]
  exact htail.2

/-- A nonempty product of primes at least four is coprime to four, exceeds two,
and has Carmichael exponent at least three. A single factor bounds the product
and its predecessor divides the exponent. This gives both lower bounds for P2. -/
theorem primeProduct_lower (P : Finset ℕ) (hne : P.Nonempty) (hp : ∀ p ∈ P, Nat.Prime p)
    (hcut : ∀ p ∈ P, 4 ≤ p) :
    Nat.Coprime (P.prod id) 4 ∧ 2 < P.prod id ∧ 3 ≤ ArithmeticFunction.carmichael (P.prod id) := by
  have hlarge (p : ℕ) (h : p ∈ P) : 2 < p := (show 2 < 4 by decide).trans_le (hcut p h)
  have hodd : Nat.Coprime (P.prod id) 2 :=
    Nat.Coprime.prod_left fun p h =>
      Nat.coprime_two_right.mpr ((hp p h).odd_of_ne_two (hlarge p h).ne')
  obtain ⟨p, h⟩ := hne
  have hprod : 0 < P.prod id := Finset.prod_pos fun q hq => (hp q hq).pos
  have hpos : 0 < ArithmeticFunction.carmichael (P.prod id) := by
    rw [carmichael_prod_eq_lcm_pred P hp]
    exact
      Nat.pos_of_ne_zero
        (Finset.lcm_ne_zero_iff.mpr fun q hq => (Nat.sub_pos_of_lt (hp q hq).one_lt).ne')
  exact
    ⟨hodd.pow_right 2, (hlarge p h).trans_le (Nat.le_of_dvd hprod (Finset.dvd_prod_of_mem id h)),
      (Nat.sub_le_sub_right (hcut p h) 1).trans
        (Nat.le_of_dvd hpos (prime_predecessor_dvd_carmichael_prime_product P p h hp))⟩

/-- Suppose L is squarefree and its prime factors are the elements of a seed set S
above C times its size, with C at least sixty. Assume at least half remain, S has
T + 1 elements bounded by x, and the stated power and divisibility bounds hold.
Then L satisfies the modulus-four input, with the displayed bounds on the factors,
product and Carmichael exponent. Recover the product from squarefreeness and use
the selected cardinality directly for the lower bounds in the progression step. -/
theorem seed_modulus_arithmetic_cutoff (C : ℕ) (hC60 : 60 ≤ C) {x N T k : ℕ} {S : Finset ℕ} {L : ℕ}
    (hx : 2 ≤ x) (hNpos : 0 < N) (hNleX : N ≤ x) (hk : 0 < k) (hkpow : k ^ 5 ≤ x ^ 3)
    (hScard : S.card = T + 1) (hTpower : (T + 1) ^ 4 ≤ x) (hS : ∀ p ∈ S, p ≤ x)
    (hLsq : Squarefree L) (hLprimeFactors : L.primeFactors = S.filter (fun p => C * S.card < p))
    (hLlambda : ArithmeticFunction.carmichael L ∣ k * N)
    (hTail : S.card ≤ 2 * (S.filter (fun p => C * S.card < p)).card) :
    Nat.Coprime L 4 ∧
      L.primeFactors.card ^ 4 ≤ x ∧
      (∀ r, r ∣ L → Nat.Prime r → r ≤ x) ∧
      2 < L ∧
      3 ≤ ArithmeticFunction.carmichael L ∧
      ReliableProp15ModFourInput L x ∧
      L ≤ x ^ (T + 1) ∧ ArithmeticFunction.carmichael L ≤ x ^ 2 := by
  have hSpos : 0 < S.card := hScard.symm ▸ Nat.succ_pos T
  have hsub : L.primeFactors ⊆ S := hLprimeFactors.symm ▸ Finset.filter_subset _ _
  have hcard := Finset.card_le_card hsub
  have hne : L.primeFactors.Nonempty := by
    rw [hLprimeFactors]
    exact Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hSpos.trans_le hTail))
  have hlarge : ∀ p ∈ L.primeFactors, 4 ≤ p := by
    intro p hp
    rw [hLprimeFactors] at hp
    exact
      (show 4 ≤ 60 by decide).trans
        (hC60.trans ((Nat.le_mul_of_pos_right C hSpos).trans (Finset.mem_filter.mp hp).2.le))
  have hp :=
    primeProduct_lower L.primeFactors hne (fun _ h => Nat.prime_of_mem_primeFactors h) hlarge
  have hprod : L.primeFactors.prod id = L := Nat.prod_primeFactors_of_squarefree hLsq
  rw [hprod] at hp
  have hFactorPower := (Nat.pow_le_pow_left (hcard.trans_eq hScard) 4).trans hTpower
  have hFactorBound : ∀ r, r ∣ L → Nat.Prime r → r ≤ x := fun r hd hr =>
    hS r (hsub (Nat.mem_primeFactors.mpr ⟨hr, hd, hLsq.ne_zero⟩))
  have hrec : (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (1 / 60 : ℝ) := by
    rw [hLprimeFactors, one_div]
    exact_mod_cast
      tail_filter_reciprocal_sum_le_inverse_cutoff S (C * S.card) 60 (by decide)
        (Nat.mul_le_mul_right _ hC60)
  have hProp15Input : ReliableProp15ModFourInput L x := ⟨hLsq, hp.1, hFactorPower, hrec⟩
  have hxone := Nat.le_of_succ_le hx
  have hLbound : L ≤ x ^ (T + 1) := by
    have hb : L.primeFactors.prod id ≤ x ^ L.primeFactors.card :=
      Finset.prod_le_pow_card L.primeFactors id x (fun p h => hS p (hsub h))
    exact hprod.symm.le.trans (hb.trans (Nat.pow_le_pow_right hxone (hcard.trans_eq hScard)))
  have hx3le5 : x ^ 3 ≤ x ^ 5 := Nat.pow_le_pow_right hxone (by norm_num only : 3 ≤ 5)
  have hkX5 : k ^ 5 ≤ x ^ 5 := le_trans hkpow hx3le5
  have hkX : k ≤ x := (Nat.pow_le_pow_iff_left (by norm_num only : 5 ≠ 0)).mp hkX5
  have hkN : k * N ≤ x ^ 2 := by
    calc
      k * N ≤ x * x := Nat.mul_le_mul hkX hNleX
      _ = x ^ 2 := by rw [pow_two]
  have hLambdaBound : ArithmeticFunction.carmichael L ≤ x ^ 2 :=
    le_trans (Nat.le_of_dvd (Nat.mul_pos hk hNpos) hLlambda) hkN
  exact ⟨hp.1, hFactorPower, hFactorBound, hp.2.1, hp.2.2, hProp15Input, hLbound, hLambdaBound⟩

/-- A prime set of size at least `s + π(c*s)` contains exactly `s`
primes above `c*s`. The small-prime count covers every excluded element. -/
theorem exists_seed_subset_exact (S : Finset ℕ) (c s : ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (hcount : s + Nat.primeCounting (c * s) ≤ S.card) :
    ∃ P : Finset ℕ, P ⊆ S ∧ P.card = s ∧ ∀ p ∈ P, c * s < p := by
  let A := S.filter (fun p => c * s < p)
  have hsmall := prime_filter_card_le_primeCounting S (c * s) hprime
  have hpart : (S.filter (fun p => p ≤ c * s)).card + A.card = S.card := by
    simpa only [A, not_le] using
      (Finset.card_filter_add_card_filter_not (s := S) (fun p => p ≤ c * s))
  have hs : s ≤ A.card := by
    apply Nat.le_of_add_le_add_left (a := (S.filter (fun p => p ≤ c * s)).card)
    rw [hpart, Nat.add_comm]
    exact (Nat.add_le_add_left hsmall s).trans hcount
  obtain ⟨P, hPA, hcard⟩ := Finset.exists_subset_card_eq hs
  exact
    ⟨P, hPA.trans (Finset.filter_subset _ _), hcard, fun p hp => (Finset.mem_filter.mp (hPA hp)).2⟩

/-- Keep precisely `s` seed primes above `c*s`. Their product has `2^s`
divisors, both reciprocal sums at most `1/c`, and Carmichael function
dividing the common predecessor multiple `M`. A bound `M ≤ R` also gives
the product and totient bounds `(R+1)^s` and `R^s`. -/
theorem exists_exact_seed_modulus (S : Finset ℕ) (c s M R : ℕ) (hc : 0 < c) (hM : 0 < M)
    (hMR : M ≤ R) (hprime : ∀ p ∈ S, p.Prime) (hprev : ∀ p ∈ S, p - 1 ∣ M)
    (hcount : s + Nat.primeCounting (c * s) ≤ S.card) :
    ∃ P : Finset ℕ,
      P ⊆ S ∧
        P.card = s ∧
          (∀ p ∈ P, c * s < p) ∧
            let L := P.prod id
            Squarefree L ∧
              L.primeFactors = P ∧
              L.divisors.card = 2 ^ s ∧
              (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) ≤ (c : ℝ)⁻¹ ∧
              (∑ p ∈ L.primeFactors, ((p : ℝ) - 1)⁻¹) ≤ (c : ℝ)⁻¹ ∧
              ArithmeticFunction.carmichael L ∣ M ∧
              ArithmeticFunction.carmichael L ≤ R ∧ L ≤ (R + 1) ^ s ∧ L.totient ≤ R ^ s := by
  obtain ⟨P, hPS, hcard, hcut⟩ := exists_seed_subset_exact S c s hprime hcount
  let L := P.prod id
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime := hprime p (hPS hp)
  have hdata := NumberTheory.PrimeProducts.squarefree_prime_product_primeFactors P hp
  have hprevR (p : ℕ) (hp : p ∈ P) : p - 1 ≤ R := (Nat.le_of_dvd hM (hprev p (hPS hp))).trans hMR
  have hlam := carmichael_prod_dvd_of_prime_predecessors_dvd P M hp (fun p hp => hprev p (hPS hp))
  have hshift : (∑ p ∈ P, ((p : ℝ) - 1)⁻¹) ≤ (c : ℝ)⁻¹ := by
    refine sum_inv_le_inv_of_card P (fun p => (p : ℝ) - 1) (Nat.cast_pos.mpr hc) ?_
    intro p hpP
    have hle := Nat.le_sub_one_of_lt (hcut p hpP)
    rw [hcard, ← Nat.cast_mul, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (hp p hpP).one_lt.le]
    exact Nat.cast_le.mpr hle
  have hrec : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ (c : ℝ)⁻¹ := by
    apply le_trans _ hshift
    apply Finset.sum_le_sum
    intro p hpP
    have hpos : (1 : ℝ) < p := by exact_mod_cast (hp p hpP).one_lt
    exact inv_anti₀ (sub_pos.mpr hpos) (sub_le_self _ zero_le_one)
  have hL : L ≤ (R + 1) ^ s := by
    rw [← hcard]
    exact Finset.prod_le_pow_card P id (R + 1) (fun p hp => Nat.sub_le_iff_le_add.mp (hprevR p hp))
  have hφ : L.totient ≤ R ^ s := by
    have he := Nat.totient_eq_div_primeFactors_mul L
    rw [Nat.prod_primeFactors_of_squarefree hdata.1,
      Nat.div_self (Nat.pos_of_ne_zero hdata.1.ne_zero), one_mul, hdata.2] at he
    rw [he, ← hcard]
    exact Finset.prod_le_pow_card P (fun p => p - 1) R hprevR
  refine
    ⟨P, hPS, hcard, hcut, hdata.1, hdata.2, ?_, ?_, ?_, hlam, (Nat.le_of_dvd hM hlam).trans hMR, hL,
      hφ⟩
  · rw [card_divisors_eq_two_pow_primeFactors_card hdata.1.ne_zero hdata.1, hdata.2, hcard]
  · rw [hdata.2]; exact hrec
  · rw [hdata.2]; exact hshift

/-- For `1 < y ≤ z`, charge the primes at most `y` to the trivial count
`y` and each larger prime to its theta weight divided by `log y`. -/
theorem prime_count_le_split {z : ℕ} {y : ℝ} (hy : 1 < y) (hyz : y ≤ z) :
    (Nat.primeCounting z : ℝ) ≤ y + Chebyshev.theta z / Real.log y := by
  let S := Nat.primesLE z
  let A := Nat.primesLE ⌊y⌋₊
  have hsub : A ⊆ S := Nat.primesLE_mono (Nat.floor_le_of_le hyz)
  have hA : (A.card : ℝ) ≤ y := by
    have hs : A ⊆ Finset.Ioc 0 ⌊y⌋₊ := fun p hp ↦
      Finset.mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
    have hcard := Finset.card_le_card hs
    rw [Nat.card_Ioc, Nat.sub_zero] at hcard
    exact
      (show (A.card : ℝ) ≤ ⌊y⌋₊ by exact_mod_cast hcard).trans
        (Nat.floor_le (zero_lt_one.trans hy).le)
  have hlarge : ((S \ A).card : ℝ) * Real.log y ≤ Chebyshev.theta z := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, ← nsmul_eq_mul, ← Finset.sum_const]
    refine
      (Finset.sum_le_sum fun p hp ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ ↦
          Real.log_nonneg (by exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).le))
    have hp' := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
    have hpy : ⌊y⌋₊ < p :=
      lt_of_not_ge fun h ↦ (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨h, hp'⟩)
    exact Real.log_le_log (zero_lt_one.trans hy) (Nat.lt_of_floor_lt hpy).le
  have hc : (S.card : ℝ) = ((S \ A).card : ℝ) + A.card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hsub).symm
  rw [← Nat.primesLE_card_eq_primeCounting, show Nat.primesLE z = S from rfl, hc]
  exact (add_le_add ((le_div_iff₀ (Real.log_pos hy)).mpr hlarge) hA).trans_eq (add_comm _ _)

/-- For positive R, the threshold 4 times 4^(4R) suffices for the seed tail:
the small primes and the Chebyshev bound on the remaining primes each cost at most n/4. -/
theorem primeCounting_half_at {R n : ℕ} (hR : 0 < R) (hn : 4 * 4 ^ (4 * R) ≤ n) :
    2 * Nat.primeCounting (R * n) ≤ n := by
  let y : ℝ := 4 ^ (4 * R)
  have hy : 1 < y := one_lt_pow₀ (by norm_num only : (1 : ℝ) < 4) (Nat.mul_pos (by decide) hR).ne'
  have hsmall : 4 * y ≤ n := by
    dsimp only [y]; exact_mod_cast hn
  have hz : n ≤ R * n := Nat.le_mul_of_pos_left n hR
  have hyz : y ≤ (R * n : ℕ) := by
    have h := (Nat.cast_le.mpr hz : (n : ℝ) ≤ (R * n : ℕ))
    linarith only [hsmall, hy, h]
  have h := prime_count_le_split hy hyz
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (R * n))
  have hl : Real.log y = (4 * (R : ℝ)) * Real.log 4 := by
    rw [show y = (4 : ℝ) ^ (4 * R) from rfl, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have ht : Chebyshev.theta (R * n : ℕ) / Real.log y ≤ (n : ℝ) / 4 := by
    apply (div_le_iff₀ (Real.log_pos hy)).mpr
    rw [hl]
    rw [Nat.cast_mul] at htheta ⊢
    linarith only [htheta]
  have hb : 2 * (Nat.primeCounting (R * n) : ℝ) ≤ n := by linarith only [h, ht, hsmall]
  exact_mod_cast hb

/-- For a fixed positive multiplier C, the prime count through C n is eventually
at most half of n. Use the explicit seed threshold in the asymptotic constructions. -/
theorem eventually_primeCounting_mul_le_half (C : ℕ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in Filter.atTop, 2 * Nat.primeCounting (C * n) ≤ n :=
  (Filter.eventually_ge_atTop _).mono fun _ h => primeCounting_half_at hC h

end PseudoPrime.AnalyticNumberTheory.AGP
