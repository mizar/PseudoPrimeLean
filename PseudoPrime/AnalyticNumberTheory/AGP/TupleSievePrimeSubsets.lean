/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveMainTerms

/-! # Prime-subset expansion of the Selberg parameter main term -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The coordinate prime supports are disjoint when the whole tuple
product is squarefree. A prime in two coordinates would divide it twice. -/
public theorem tuple_prime_support_disjoint {ι : Type*} [Fintype ι] {r : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) : Set.PairwiseDisjoint Set.univ (fun i ↦ (r i).primeFactors) := by
  classical
  intro i _ j _ hij
  have hdiv : r i * r j ∣ ∏ i, r i := by
    rw [← Finset.prod_pair (f := r) hij]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  exact (Nat.coprime_of_squarefree_mul (hr.squarefree_of_dvd hdiv)).disjoint_primeFactors

/-- Recover the primes of the whole product as the union of the
coordinate supports. Positivity of all coordinates excludes the zero case. -/
private theorem tuple_prime_support_union {ι : Type*} [Fintype ι] (r : ι → ℕ) (hr : ∀ i, r i ≠ 0) :
    (Finset.univ.biUnion fun i ↦ (r i).primeFactors) = (∏ i, r i).primeFactors := by
  classical
  have hp : (∏ i, r i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr i
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hi
    exact
      Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (Finset.dvd_prod_of_mem r (Finset.mem_univ i)), hp⟩
  · obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp h
    obtain ⟨i, _, hi⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hpd
    exact ⟨i, Nat.mem_primeFactors.mpr ⟨hpp, hi, hr i⟩⟩

/-- Keep the selected primes in each coordinate of a squarefree tuple.
For admissible selections this returns the corresponding divisor tuple. -/
@[expose]
public noncomputable def primeDivisorTuple {ι : Type*} (r : ι → ℕ) (Q : Finset ℕ) (i : ι) : ℕ :=
  ∏ p ∈ Q ∩ (r i).primeFactors, p

/-- For any prime selection the reconstructed coordinate divides the
corresponding input coordinate. This uses only that its chosen primes occur there. -/
public theorem prime_divisor_tuple_dvd {ι : Type*} (r : ι → ℕ) (Q : Finset ℕ) (i : ι) :
    primeDivisorTuple r Q i ∣ r i :=
  (Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right).trans
    (Nat.prod_primeFactors_dvd _)

/-- The coordinate prime support is obtained by restricting the selection
to the primes of the input coordinate. -/
public theorem prime_divisor_tuple_factors {ι : Type*} (r : ι → ℕ) (Q : Finset ℕ) (i : ι) :
    (primeDivisorTuple r Q i).primeFactors = Q ∩ (r i).primeFactors := by
  exact Nat.primeFactors_prod fun p hp ↦ (Nat.mem_primeFactors.mp (Finset.mem_inter.mp hp).2).1

/-- On a squarefree input the product of the reconstructed coordinates is
exactly the product of the selected primes. Use disjointness of coordinate
supports to multiply without repetition. -/
public theorem prime_divisor_tuple_prod {ι : Type*} [Fintype ι] {r : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) {Q : Finset ℕ} (hQ : Q ⊆ (∏ i, r i).primeFactors) :
    (∏ i, primeDivisorTuple r Q i) = ∏ p ∈ Q, p := by
  classical
  have hdis :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) (fun i ↦ Q ∩ (r i).primeFactors) := by
    intro i _ j _ hij
    exact
      (tuple_prime_support_disjoint hr (Set.mem_univ i) (Set.mem_univ j) hij).mono
        Finset.inter_subset_right Finset.inter_subset_right
  have hn (i : ι) : r i ≠ 0 := Finset.prod_ne_zero_iff.mp hr.ne_zero i (Finset.mem_univ i)
  have hu : Finset.univ.biUnion (fun i ↦ Q ∩ (r i).primeFactors) = Q := by
    ext p
    rw [Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Finset.mem_inter]
    refine ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ ?_⟩
    have hb := hQ hp
    rw [← tuple_prime_support_union r hn, Finset.mem_biUnion] at hb
    exact ⟨hb.choose, hp, hb.choose_spec.2⟩
  simp only [primeDivisorTuple, ← Finset.prod_biUnion hdis, hu]

/-- The product of a divisor tuple identifies the selected prime set.
This is the left inverse of the reconstruction on subsets of the input support. -/
public theorem prime_divisor_tuple_support {ι : Type*} [Fintype ι] {r : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) {Q : Finset ℕ} (hQ : Q ⊆ (∏ i, r i).primeFactors) :
    (∏ i, primeDivisorTuple r Q i).primeFactors = Q := by
  rw [prime_divisor_tuple_prod hr hQ]
  exact Nat.primeFactors_prod fun _ hp ↦ (Nat.mem_primeFactors.mp (hQ hp)).1

/-- Every coordinatewise divisor of a squarefree tuple is reconstructed
by the prime support of its product. Disjointness forces each selected
prime back into its original coordinate. -/
public theorem prime_divisor_tuple_recover {ι : Type*} [Fintype ι] {r d : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) (hd : ∀ i, d i ∣ r i) :
    primeDivisorTuple r (∏ i, d i).primeFactors = d := by
  classical
  have hdp : Squarefree (∏ i, d i) :=
    hr.squarefree_of_dvd (Finset.prod_dvd_prod_of_dvd d r fun i _ ↦ hd i)
  have hd0 (i : ι) := Finset.prod_ne_zero_iff.mp hdp.ne_zero i (Finset.mem_univ i)
  have hr0 (i : ι) := Finset.prod_ne_zero_iff.mp hr.ne_zero i (Finset.mem_univ i)
  funext i
  have hi : (∏ j, d j).primeFactors ∩ (r i).primeFactors = (d i).primeFactors := by
    ext p
    simp only [Finset.mem_inter, ← tuple_prime_support_union d hd0, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨j, hj⟩, hp⟩ ↦ ?_, fun hp ↦ ⟨⟨i, hp⟩, Nat.primeFactors_mono (hd i) (hr0 i) hp⟩⟩
    have hpr := Nat.primeFactors_mono (hd j) (hr0 j) hj
    have hij : i = j := by
      by_contra hn
      exact
        Finset.disjoint_left.mp
          (tuple_prime_support_disjoint hr (Set.mem_univ i) (Set.mem_univ j) hn) hp hpr
    exact hij ▸ hj
  rw [primeDivisorTuple, hi,
    Nat.prod_primeFactors_of_squarefree
      (hdp.squarefree_of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ i)))]

/-- Reindex the divisor sum by subsets of the primes of a single input.
The ambient support may contain other tuples, provided it contains every
coordinatewise divisor of this input. -/
public theorem sum_tuple_divisors_powerset {ι : Type*} [Fintype ι] {D : Finset (ι → ℕ)} {r : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) (hD : ∀ d : ι → ℕ, (∀ i, d i ∣ r i) → d ∈ D) (f : (ι → ℕ) → ℝ) :
    (∑ d ∈ D with ∀ i, d i ∣ r i, f d) =
      ∑ Q ∈ (∏ i, r i).primeFactors.powerset, f (primeDivisorTuple r Q) := by
  classical
  symm
  refine
    Finset.sum_bij (fun Q _ ↦ primeDivisorTuple r Q) (fun Q _ ↦ ?_) (fun Q₁ h₁ Q₂ h₂ h ↦ ?_)
      (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
  · exact Finset.mem_filter.mpr ⟨hD _ (prime_divisor_tuple_dvd r Q), prime_divisor_tuple_dvd r Q⟩
  · rw [← prime_divisor_tuple_support hr (Finset.mem_powerset.mp h₁), ←
      prime_divisor_tuple_support hr (Finset.mem_powerset.mp h₂), h]
  · have hd' := (Finset.mem_filter.mp hd).2
    refine ⟨(∏ i, d i).primeFactors, Finset.mem_powerset.mpr ?_, prime_divisor_tuple_recover hr hd'⟩
    exact Nat.primeFactors_mono (Finset.prod_dvd_prod_of_dvd d r fun i _ ↦ hd' i) hr.ne_zero

/-- The Möbius sign times a divisor tuple's product contributes a factor
`-p` for each selected prime. This is the numerator of the local kernel. -/
public theorem prime_divisor_tuple_signed_prod {ι : Type*} [Fintype ι] {r : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) {Q : Finset ℕ} (hQ : Q ⊆ (∏ i, r i).primeFactors) :
    ((ArithmeticFunction.moebius (∏ i, primeDivisorTuple r Q i) : ℤ) : ℝ) *
        (∏ i, primeDivisorTuple r Q i : ℕ) =
      ∏ p ∈ Q, -(p : ℝ) := by
  have hp (p : ℕ) (hpQ : p ∈ Q) := (Nat.mem_primeFactors.mp (hQ hpQ)).1
  rw [prime_divisor_tuple_prod hr hQ,
    ArithmeticFunction.isMultiplicative_moebius.map_prod_of_prime Q hp, Int.cast_prod,
    Nat.cast_prod, ← Finset.prod_mul_distrib]
  exact
    Finset.prod_congr rfl fun p hpQ ↦ by
      rw [ArithmeticFunction.moebius_apply_prime (hp p hpQ), Int.cast_neg, Int.cast_one,
        neg_one_mul]

/-- After substituting both coefficient transforms, every divisor pair is
a pair of prime selections. The numerator of the kernel is the product
of the signed selected primes on each side. -/
public theorem sum_maynard_coeff_prime_subsets {ι : Type*} [Fintype ι] (D S : Finset (ι → ℕ))
    (ω : ℕ → ℕ) (y : (ι → ℕ) → ℝ) (K : (ι → ℕ) → (ι → ℕ) → ℝ) (hS : ∀ r ∈ S, Squarefree (∏ i, r i))
    (hD : ∀ r ∈ S, ∀ d : ι → ℕ, (∀ i, d i ∣ r i) → d ∈ D) :
    (∑ d ∈ D, ∑ e ∈ D, maynardTupleCoeff S ω y d * maynardTupleCoeff S ω y e * K d e) =
      ∑ r ∈ S,
        (y r / sieveLocalDenom ω (∏ i, r i)) *
          ∑ s ∈ S,
            (y s / sieveLocalDenom ω (∏ i, s i)) *
              ∑ Q ∈ (∏ i, r i).primeFactors.powerset,
                ∑ U ∈ (∏ i, s i).primeFactors.powerset,
                  (∏ p ∈ Q, -(p : ℝ)) * (∏ p ∈ U, -(p : ℝ)) *
                    K (primeDivisorTuple r Q) (primeDivisorTuple s U) := by
  classical
  rw [sum_maynard_coeff_pair]
  refine
    Finset.sum_congr rfl fun r hr ↦ congrArg (fun x : ℝ ↦ y r / sieveLocalDenom ω (∏ i, r i) * x) ?_
  refine
    Finset.sum_congr rfl fun s hs ↦ congrArg (fun x : ℝ ↦ y s / sieveLocalDenom ω (∏ i, s i) * x) ?_
  rw [sum_tuple_divisors_powerset (hS r hr) (hD r hr)]
  refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  rw [sum_tuple_divisors_powerset (hS s hs) (hD s hs)]
  exact
    Finset.sum_congr rfl fun U hU ↦ by
      rw [prime_divisor_tuple_signed_prod (hS r hr) (Finset.mem_powerset.mp hQ),
        prime_divisor_tuple_signed_prod (hS s hs) (Finset.mem_powerset.mp hU)]

/-- For squarefree arguments the least common multiple is exactly the
product of the union of their prime supports. -/
private theorem sieve_lcm_prime_union {m n : ℕ} (hm : Squarefree m) (hn : Squarefree n) :
    Nat.lcm m n = ∏ p ∈ m.primeFactors ∪ n.primeFactors, p := by
  have hm' : m ∣ ∏ p ∈ m.primeFactors ∪ n.primeFactors, p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
    exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
  have hn' : n ∣ ∏ p ∈ m.primeFactors ∪ n.primeFactors, p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right
  refine Nat.dvd_antisymm (Nat.lcm_dvd hm' hn') ?_
  refine (Finset.prod_dvd_prod_of_subset _ _ _ ?_).trans (Nat.prod_primeFactors_dvd _)
  intro p hp
  have hne := Nat.lcm_ne_zero hm.ne_zero hn.ne_zero
  exact
    (Finset.mem_union.mp hp).elim (fun h ↦ Nat.primeFactors_mono (Nat.dvd_lcm_left m n) hne h)
      (fun h ↦ Nat.primeFactors_mono (Nat.dvd_lcm_right m n) hne h)

/-- When the componentwise least common multiples are pairwise coprime,
their product consists of the union of the selected primes on both sides,
each taken once. This gives the denominator of the expanded moment. -/
public theorem prime_divisor_pair_lcm_prod {ι : Type*} [Fintype ι] {r s : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) (hs : Squarefree (∏ i, s i)) {Q U : Finset ℕ}
    (hQ : Q ⊆ (∏ i, r i).primeFactors) (hU : U ⊆ (∏ i, s i).primeFactors)
    (hc :
      Set.Pairwise (↑(Finset.univ : Finset ι))
        (Nat.Coprime.onFun fun i ↦ Nat.lcm (primeDivisorTuple r Q i) (primeDivisorTuple s U i))) :
    (∏ i, Nat.lcm (primeDivisorTuple r Q i) (primeDivisorTuple s U i)) = ∏ p ∈ Q ∪ U, p := by
  classical
  let d := primeDivisorTuple r Q
  let e := primeDivisorTuple s U
  let P (i : ι) := (d i).primeFactors ∪ (e i).primeFactors
  have hsq {t : ι → ℕ} (ht : Squarefree (∏ i, t i)) (V : Finset ℕ) (i : ι) :
    Squarefree (primeDivisorTuple t V i) :=
    ht.squarefree_of_dvd
      ((prime_divisor_tuple_dvd t V i).trans (Finset.dvd_prod_of_mem t (Finset.mem_univ i)))
  have hl (i : ι) : Nat.lcm (d i) (e i) = ∏ p ∈ P i, p :=
    sieve_lcm_prime_union (hsq hr Q i) (hsq hs U i)
  have hf (i : ι) : (Nat.lcm (d i) (e i)).primeFactors = P i := by
    rw [hl]
    exact
      Nat.primeFactors_prod fun p hp ↦
        (Finset.mem_union.mp hp).elim (fun h ↦ (Nat.mem_primeFactors.mp h).1)
          (fun h ↦ (Nat.mem_primeFactors.mp h).1)
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) P := by
    intro i hi j hj hij
    change Disjoint (P i) (P j)
    rw [← hf i, ← hf j]
    exact (hc hi hj hij).disjoint_primeFactors
  have hu : Finset.univ.biUnion P = Q ∪ U := by
    have hqd : Finset.univ.biUnion (fun i ↦ (d i).primeFactors) = Q :=
      (tuple_prime_support_union d (fun i ↦ (hsq hr Q i).ne_zero)).trans
        (prime_divisor_tuple_support hr hQ)
    have hue : Finset.univ.biUnion (fun i ↦ (e i).primeFactors) = U :=
      (tuple_prime_support_union e (fun i ↦ (hsq hs U i).ne_zero)).trans
        (prime_divisor_tuple_support hs hU)
    rw [← hqd, ← hue]
    ext p
    simp only [P, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, exists_or]
  change (∏ i, Nat.lcm (d i) (e i)) = _
  simp only [hl, ← Finset.prod_biUnion hd, hu]

/-- The primes of a componentwise least common multiple are precisely the
selected primes assigned to that coordinate on at least one side. -/
private theorem prime_divisor_pair_lcm_factors {ι : Type*} [Fintype ι] {r s : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) (hs : Squarefree (∏ i, s i)) (Q U : Finset ℕ) (i : ι) :
    (Nat.lcm (primeDivisorTuple r Q i) (primeDivisorTuple s U i)).primeFactors =
      (Q ∩ (r i).primeFactors) ∪ (U ∩ (s i).primeFactors) := by
  have hsq {t : ι → ℕ} (ht : Squarefree (∏ i, t i)) (V : Finset ℕ) :
    Squarefree (primeDivisorTuple t V i) :=
    ht.squarefree_of_dvd
      ((prime_divisor_tuple_dvd t V i).trans (Finset.dvd_prod_of_mem t (Finset.mem_univ i)))
  rw [sieve_lcm_prime_union (hsq hr Q) (hsq hs U)]
  rw [Nat.primeFactors_prod
      (fun p hp ↦
        (Finset.mem_union.mp hp).elim (fun h ↦ (Nat.mem_primeFactors.mp h).1)
          (fun h ↦ (Nat.mem_primeFactors.mp h).1)),
    prime_divisor_tuple_factors, prime_divisor_tuple_factors]

/-- The arithmetic compatibility condition is exactly that every prime
selected on both sides is assigned to the same coordinate. -/
public theorem prime_divisor_pair_compat_iff {ι : Type*} [Fintype ι] {r s : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) (hs : Squarefree (∏ i, s i)) (Q U : Finset ℕ) :
    Set.Pairwise (↑(Finset.univ : Finset ι))
        (Nat.Coprime.onFun fun i ↦ Nat.lcm (primeDivisorTuple r Q i) (primeDivisorTuple s U i)) ↔
      ∀ p ∈ Q ∩ U, ∀ i j, p ∈ (r i).primeFactors → p ∈ (s j).primeFactors → i = j := by
  classical
  let q (i : ι) := Nat.lcm (primeDivisorTuple r Q i) (primeDivisorTuple s U i)
  have ht (i : ι) : (q i).primeFactors = (Q ∩ (r i).primeFactors) ∪ (U ∩ (s i).primeFactors) :=
    prime_divisor_pair_lcm_factors hr hs Q U i
  have hne (i : ι) : q i ≠ 0 :=
    Nat.lcm_ne_zero
      ((Finset.prod_pos fun p hp ↦ (Nat.mem_primeFactors.mp (Finset.mem_inter.mp hp).2).1.pos).ne')
      ((Finset.prod_pos fun p hp ↦ (Nat.mem_primeFactors.mp (Finset.mem_inter.mp hp).2).1.pos).ne')
  change Set.Pairwise (↑(Finset.univ : Finset ι)) (Nat.Coprime.onFun q) ↔ _
  constructor
  · intro hc p hp i j hi hj
    by_contra hij
    have hpi : p ∈ (q i).primeFactors := by
      rw [ht]
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).1, hi⟩)
    have hpj : p ∈ (q j).primeFactors := by
      rw [ht]
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).2, hj⟩)
    exact
      Finset.disjoint_left.mp (hc (Finset.mem_univ i) (Finset.mem_univ j) hij).disjoint_primeFactors
        hpi hpj
  · intro h i _ j _ hij
    refine Nat.coprime_of_dvd fun p hp hpi hpj ↦ ?_
    have hmem (k : ι) (hk : p ∣ q k) :=
      Finset.mem_union.mp (ht k ▸ Nat.mem_primeFactors.mpr ⟨hp, hk, hne k⟩)
    rcases hmem i hpi with hi | hi <;> rcases hmem j hpj with hj | hj
    · exact
        Finset.disjoint_left.mp
          (tuple_prime_support_disjoint hr (Set.mem_univ i) (Set.mem_univ j) hij)
          (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2
    · exact
        hij
          (h p (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hj).1⟩) i j
            (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2)
    · exact
        hij
          (h p (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hj).1, (Finset.mem_inter.mp hi).1⟩) j i
              (Finset.mem_inter.mp hj).2 (Finset.mem_inter.mp hi).2).symm
    · exact
        Finset.disjoint_left.mp
          (tuple_prime_support_disjoint hs (Set.mem_univ i) (Set.mem_univ j) hij)
          (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2

/-- With the arithmetic compatibility condition, the signed numerator
divided by the combined modulus separates as a factor `Y / W` and one
factor per selected prime. A prime selected on both sides contributes
`p`, and a prime selected on just one side contributes `-1`. -/
public theorem prime_divisor_pair_main_prod {ι : Type*} [Fintype ι] {r s : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) (hs : Squarefree (∏ i, s i)) {Q U : Finset ℕ}
    (hQ : Q ⊆ (∏ i, r i).primeFactors) (hU : U ⊆ (∏ i, s i).primeFactors) (W Y : ℕ)
    (hc :
      Set.Pairwise (↑(Finset.univ : Finset ι))
        (Nat.Coprime.onFun fun i ↦ Nat.lcm (primeDivisorTuple r Q i) (primeDivisorTuple s U i))) :
    (∏ p ∈ Q, -(p : ℝ)) * (∏ p ∈ U, -(p : ℝ)) *
        tuplePairCountMain Finset.univ W Y (primeDivisorTuple r Q) (primeDivisorTuple s U) =
      (Y : ℝ) / W * ∏ p ∈ Q ∪ U, if p ∈ Q ∧ p ∈ U then (p : ℝ) else -1 := by
  classical
  rw [tuplePairCountMain, ite_eq_left hc, prime_divisor_pair_lcm_prod hr hs hQ hU hc, Nat.cast_mul,
    Nat.cast_prod]
  have h (T : Finset ℕ) (hT : T ⊆ Q ∪ U) :
    (∏ p ∈ Q ∪ U, if p ∈ T then -(p : ℝ) else 1) = ∏ p ∈ T, -(p : ℝ) := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hT]
  rw [← h Q Finset.subset_union_left, ← h U Finset.subset_union_right]
  calc
    _ =
        (Y : ℝ) / W *
          ((∏ p ∈ Q ∪ U, if p ∈ Q then -(p : ℝ) else 1) *
              (∏ p ∈ Q ∪ U, if p ∈ U then -(p : ℝ) else 1) /
            ∏ p ∈ Q ∪ U, (p : ℝ)) :=
      by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    _ = _ := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      refine congrArg ((Y : ℝ) / W * ·) (Finset.prod_congr rfl fun p hp ↦ ?_)
      have hp' : (p : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr
          ((Finset.mem_union.mp hp).elim (fun h ↦ (Nat.mem_primeFactors.mp (hQ h)).1.ne_zero)
            (fun h ↦ (Nat.mem_primeFactors.mp (hU h)).1.ne_zero))
      by_cases hq : p ∈ Q
      · by_cases hu : p ∈ U
        · simp only [hq, hu, and_self, ite_true, neg_mul_neg, mul_div_cancel_right₀ _ hp']
        · simp only [hq, hu, and_false, ite_true, ite_false, mul_one, neg_div, div_self hp']
      · have hu := (Finset.mem_union.mp hp).resolve_left hq
        simp only [hq, hu, false_and, ite_true, ite_false, one_mul, neg_div, div_self hp']

/-- The product contributed by the selected primes. A conflicting
assignment of a common prime gives zero. For a compatible assignment the
product uses the one-prime factors after choosing whether to keep the prime. -/
@[expose]
public noncomputable def selectedPrimePairProd {ι : Type*} (r s : ι → ℕ) (Q U : Finset ℕ) : ℝ := by
  classical
    exact
    if ∀ p ∈ Q ∩ U, ∀ i j, p ∈ (r i).primeFactors → p ∈ (s j).primeFactors → i = j then
      ∏ p ∈ Q ∪ U, if p ∈ Q ∧ p ∈ U then (p : ℝ) else -1
    else 0

/-- The signed kernel on each actual divisor pair is the product of the
factors for its selected primes. Incompatible pairs contribute zero on both
sides of the identity. -/
public theorem prime_divisor_pair_main_eq {ι : Type*} [Fintype ι] {r s : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) (hs : Squarefree (∏ i, s i)) {Q U : Finset ℕ}
    (hQ : Q ⊆ (∏ i, r i).primeFactors) (hU : U ⊆ (∏ i, s i).primeFactors) (W Y : ℕ) :
    (∏ p ∈ Q, -(p : ℝ)) * (∏ p ∈ U, -(p : ℝ)) *
        tuplePairCountMain Finset.univ W Y (primeDivisorTuple r Q) (primeDivisorTuple s U) =
      (Y : ℝ) / W * selectedPrimePairProd r s Q U := by
  classical
  by_cases hc : ∀ p ∈ Q ∩ U, ∀ i j, p ∈ (r i).primeFactors → p ∈ (s j).primeFactors → i = j
  · rw [selectedPrimePairProd, ite_eq_left hc]
    exact
      prime_divisor_pair_main_prod hr hs hQ hU W Y
        ((prime_divisor_pair_compat_iff hr hs Q U).mpr hc)
  · rw [tuplePairCountMain, ite_eq_right (mt (prime_divisor_pair_compat_iff hr hs Q U).mp hc),
      selectedPrimePairProd, ite_eq_right hc, mul_zero, mul_zero]

/-- Expand the quadratic main term for an arbitrary seed profile over
the prime subsets of the two input products. -/
public theorem maynard_param_main_prime_subsets_of_profile {ι : Type*} [Fintype ι] (A B : ι → ℕ)
    (W v R Y : ℕ) (y : (ι → ℕ) → ℝ) :
    let S := maynardAffineInput A B W R
    let D := maynardDivisorTuples S R
    let coeff :=
      maynardTupleCoeff (maynardAffineInput A B W R) (affineSieveRootCount Finset.univ A B) y
    let ω := affineSieveRootCount Finset.univ A B
    (∑ d ∈ D,
        ∑ e ∈ D,
          coeff d * coeff e *
            ((tuplePairRoot Finset.univ A B d e W v).elim 0
              (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))) =
      ∑ r ∈ S,
        (y r / sieveLocalDenom ω (∏ i, r i)) *
          ∑ s ∈ S,
            (y s / sieveLocalDenom ω (∏ i, s i)) *
              ((Y : ℝ) / W *
                ∑ Q ∈ (∏ i, r i).primeFactors.powerset,
                  ∑ U ∈ (∏ i, s i).primeFactors.powerset, selectedPrimePairProd r s Q U) := by
  classical
  intro S D coeff ω
  rw [maynard_param_main_eq_of_profile A B W v R Y y]
  have hs (r : ι → ℕ) (hr : r ∈ S) : Squarefree (∏ i, r i) ∧ (∏ i, r i) ≤ R :=
    ⟨(Finset.mem_filter.mp hr).2.1, (Finset.mem_filter.mp hr).2.2.1⟩
  have hd (r : ι → ℕ) (hr : r ∈ S) (d : ι → ℕ) (h : ∀ i, d i ∣ r i) : d ∈ D :=
    (mem_maynard_divisor_tuples (fun s hs' ↦ Nat.pos_of_ne_zero (hs s hs').1.ne_zero)
          (fun s hs' ↦ (hs s hs').2)).mpr
      ⟨r, hr, h⟩
  change
    (∑ d ∈ D,
        ∑ e ∈ D,
          maynardTupleCoeff S ω y d * maynardTupleCoeff S ω y e *
            tuplePairCountMain Finset.univ W Y d e) =
      _
  rw [sum_maynard_coeff_prime_subsets D S ω y _ (fun r hr ↦ (hs r hr).1) hd]
  refine
    Finset.sum_congr rfl fun r hr ↦ congrArg (fun x : ℝ ↦ y r / sieveLocalDenom ω (∏ i, r i) * x) ?_
  refine
    Finset.sum_congr rfl fun s hs' ↦
      congrArg (fun x : ℝ ↦ y s / sieveLocalDenom ω (∏ i, s i) * x) ?_
  simp only [Finset.mul_sum]
  exact
    Finset.sum_congr rfl fun Q hQ ↦
      Finset.sum_congr rfl fun U hU ↦
        prime_divisor_pair_main_eq (hs r hr).1 (hs s hs').1 (Finset.mem_powerset.mp hQ)
          (Finset.mem_powerset.mp hU) W Y

/-- Expand the concrete Maynard profile's main term over prime subsets. -/
public theorem maynard_param_main_prime_subsets {ι : Type*} [Fintype ι] (A B : ι → ℕ)
    (W v R Y : ℕ) :
    let S := maynardAffineInput A B W R
    let D := maynardDivisorTuples S R
    let coeff := maynardAffineCoeff A B W R
    let y (r : ι → ℕ) := maynardProfile (fun i ↦ Real.log (r i) / Real.log R)
    let ω := affineSieveRootCount Finset.univ A B
    (∑ d ∈ D,
        ∑ e ∈ D,
          coeff d * coeff e *
            ((tuplePairRoot Finset.univ A B d e W v).elim 0
              (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))) =
      ∑ r ∈ S,
        (y r / sieveLocalDenom ω (∏ i, r i)) *
          ∑ s ∈ S,
            (y s / sieveLocalDenom ω (∏ i, s i)) *
              ((Y : ℝ) / W *
                ∑ Q ∈ (∏ i, r i).primeFactors.powerset,
                  ∑ U ∈ (∏ i, s i).primeFactors.powerset, selectedPrimePairProd r s Q U) := by
  simpa only [maynardAffineCoeff] using
    maynard_param_main_prime_subsets_of_profile A B W v R Y
      (fun r ↦ maynardProfile (fun i ↦ Real.log (r i) / Real.log R))

/-- The unique coordinate containing a prime of a squarefree tuple. -/
@[expose]
public noncomputable def tuplePrimeCoordinate {ι : Type*} (r : ι → ℕ) (p : ℕ) : Option ι := by
  classical exact if h : ∃ i, p ∈ (r i).primeFactors then some h.choose else none

/-- A prime in one coordinate of a squarefree tuple is assigned to that unique coordinate. -/
public theorem tuple_prime_coordinate_eq {ι : Type*} [Fintype ι] {r : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) {p : ℕ} {i : ι} (hp : p ∈ (r i).primeFactors) :
    tuplePrimeCoordinate r p = some i := by
  classical
  have h : ∃ j, p ∈ (r j).primeFactors := ⟨i, hp⟩
  rw [tuplePrimeCoordinate, dite_eq_left h]
  congr 1
  by_contra hn
  exact
    Finset.disjoint_left.mp
      (tuple_prime_support_disjoint hr (Set.mem_univ h.choose) (Set.mem_univ i) hn) h.choose_spec hp

private theorem tuple_prime_coordinate_ne_none {ι : Type*} [Fintype ι] {r : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) {p : ℕ} :
    tuplePrimeCoordinate r p ≠ none ↔ p ∈ (∏ i, r i).primeFactors := by
  classical
  rw [←
    tuple_prime_support_union r
      (fun i ↦ Finset.prod_ne_zero_iff.mp hr.ne_zero i (Finset.mem_univ i)),
    Finset.mem_biUnion]
  by_cases h : ∃ j, p ∈ (r j).primeFactors
  · rw [tuplePrimeCoordinate, dite_eq_left h]
    exact ⟨fun _ ↦ ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩, fun _ ↦ Option.some_ne_none _⟩
  · rw [tuplePrimeCoordinate, dite_eq_right h]
    exact ⟨fun hn ↦ (hn rfl).elim, fun ⟨i, _, hi⟩ ↦ (h ⟨i, hi⟩).elim⟩

/-- Return the assigned coordinate when the prime is kept in the
divisor subset. The omitted choice is represented by `none`. -/
@[expose]
public noncomputable def keptPrimeCoordinate {ι : Type*} (r : ι → ℕ) (Q : Finset ℕ) (p : ℕ) :
    Option ι :=
  if p ∈ Q then tuplePrimeCoordinate r p else none

/-- Taking a subset of the primes of a tuple is equivalent to independently
keeping or removing its coordinate at each prime in the ambient set. -/
public theorem sum_prime_coordinate_choices {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) {P : Finset ℕ} (hP : (∏ i, r i).primeFactors ⊆ P)
    (f : (↥P → Option ι) → ℝ) :
    (∑ Q ∈ (∏ i, r i).primeFactors.powerset, f (fun p ↦ keptPrimeCoordinate r Q p.val)) =
      ∑
        e ∈
          Fintype.piFinset
            (fun p : ↥P ↦ ({none, tuplePrimeCoordinate r p.val} : Finset (Option ι))),
        f e := by
  classical
  refine
    Finset.sum_bij (fun Q _ p ↦ keptPrimeCoordinate r Q p.val) (fun Q hQ ↦ ?_)
      (fun Q hQ U hU h ↦ ?_) (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  · refine Fintype.mem_piFinset.mpr fun p ↦ ?_
    by_cases hp : p.val ∈ Q
    · rw [keptPrimeCoordinate, ite_eq_left hp]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [keptPrimeCoordinate, ite_eq_right hp]
      exact Finset.mem_insert_self _ _
  · ext p
    by_cases hp : p ∈ (∏ i, r i).primeFactors
    · have h' := congrFun h ⟨p, hP hp⟩
      have hn := (tuple_prime_coordinate_ne_none hr).mpr hp
      change keptPrimeCoordinate r Q p = keptPrimeCoordinate r U p at h'
      constructor
      · intro hq
        by_contra hu
        rw [keptPrimeCoordinate, ite_eq_left hq, keptPrimeCoordinate, ite_eq_right hu] at h'
        exact hn h'
      · intro hu
        by_contra hq
        rw [keptPrimeCoordinate, ite_eq_right hq, keptPrimeCoordinate, ite_eq_left hu] at h'
        exact hn h'.symm
    · exact
        iff_of_false (fun hq ↦ hp (Finset.mem_powerset.mp hQ hq))
          (fun hu ↦ hp (Finset.mem_powerset.mp hU hu))
  · let Q : Finset ℕ := (P.attach.filter fun p ↦ e p ≠ none).image Subtype.val
    have hmem (p : ↥P) : p.val ∈ Q ↔ e p ≠ none := by
      change p.val ∈ (P.attach.filter fun p ↦ e p ≠ none).image Subtype.val ↔ _
      rw [Finset.mem_image]
      refine
        ⟨fun ⟨q, hq, hpq⟩ ↦ ?_, fun hp ↦
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp⟩, rfl⟩⟩
      exact (Subtype.ext hpq : q = p) ▸ (Finset.mem_filter.mp hq).2
    have he' (p : ↥P) := Finset.mem_insert.mp (Fintype.mem_piFinset.mp he p)
    have hQ : Q ⊆ (∏ i, r i).primeFactors := by
      intro p hp
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hp
      have hn := (hmem q).mp (hq ▸ hp)
      have hc := Finset.mem_singleton.mp ((he' q).resolve_left hn)
      exact hq ▸ (tuple_prime_coordinate_ne_none hr).mp (hc ▸ hn)
    refine ⟨Q, Finset.mem_powerset.mpr hQ, ?_⟩
    funext p
    by_cases hp : p.val ∈ Q
    · rw [keptPrimeCoordinate, ite_eq_left hp]
      exact (Finset.mem_singleton.mp ((he' p).resolve_left ((hmem p).mp hp))).symm
    · rw [keptPrimeCoordinate, ite_eq_right hp]
      exact (not_not.mp (mt (hmem p).mpr hp)).symm

/-- The selected-set kernel is the product of the local kernels, including
unit factors at unused primes and a zero factor for any conflicting prime. -/
private theorem selected_prime_pair_eq_prod {ι : Type*} [Fintype ι] {r s : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) (hs : Squarefree (∏ i, s i)) {Q U P : Finset ℕ}
    (hQ : Q ⊆ (∏ i, r i).primeFactors) (hU : U ⊆ (∏ i, s i).primeFactors) (hP : Q ∪ U ⊆ P) :
    selectedPrimePairProd r s Q U =
      ∏ p : ↥P,
        maynardLocalPair p.val (keptPrimeCoordinate r Q p.val) (keptPrimeCoordinate s U p.val) := by
  classical
  rw [Finset.prod_coe_sort P
      (fun p ↦ maynardLocalPair p (keptPrimeCoordinate r Q p) (keptPrimeCoordinate s U p))]
  by_cases hc : ∀ p ∈ Q ∩ U, ∀ i j, p ∈ (r i).primeFactors → p ∈ (s j).primeFactors → i = j
  · rw [selectedPrimePairProd, ite_eq_left hc]
    calc
      _ = ∏ p ∈ Q ∪ U, maynardLocalPair p (keptPrimeCoordinate r Q p) (keptPrimeCoordinate s U p) :=
        by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hcoord {t : ι → ℕ} (ht : Squarefree (∏ i, t i)) (hp : p ∈ (∏ i, t i).primeFactors) :
          ∃ i, p ∈ (t i).primeFactors := by
          rw [←
            tuple_prime_support_union t
              (fun i ↦ Finset.prod_ne_zero_iff.mp ht.ne_zero i (Finset.mem_univ i)),
            Finset.mem_biUnion] at hp
          obtain ⟨i, _, hi⟩ := hp
          exact ⟨i, hi⟩
        by_cases hq : p ∈ Q
        · obtain ⟨i, hi⟩ := hcoord hr (hQ hq)
          rw [keptPrimeCoordinate, ite_eq_left hq, tuple_prime_coordinate_eq hr hi]
          by_cases hu : p ∈ U
          · obtain ⟨j, hj⟩ := hcoord hs (hU hu)
            rw [keptPrimeCoordinate, ite_eq_left hu, tuple_prime_coordinate_eq hs hj]
            have hij := hc p (Finset.mem_inter.mpr ⟨hq, hu⟩) i j hi hj
            simp only [hq, hu, and_self, ite_true, maynardLocalPair, hij]
          · rw [keptPrimeCoordinate, ite_eq_right hu, ite_eq_right (fun h ↦ hu h.2)]
            rfl
        · have hu := (Finset.mem_union.mp hp).resolve_left hq
          obtain ⟨j, hj⟩ := hcoord hs (hU hu)
          rw [keptPrimeCoordinate, ite_eq_right hq, keptPrimeCoordinate, ite_eq_left hu,
            tuple_prime_coordinate_eq hs hj, ite_eq_right (fun h ↦ hq h.1)]
          rfl
      _ = _ :=
        Finset.prod_subset hP fun p _ hp ↦ by
          rw [keptPrimeCoordinate, ite_eq_right (fun h ↦ hp (Finset.mem_union_left _ h)),
            keptPrimeCoordinate, ite_eq_right (fun h ↦ hp (Finset.mem_union_right _ h))]
          rfl
  · rw [selectedPrimePairProd, ite_eq_right hc]
    simp only [not_forall] at hc
    obtain ⟨p, hp, i, j, hi, hj, hij⟩ := hc
    obtain ⟨hq, hu⟩ := Finset.mem_inter.mp hp
    symm
    refine Finset.prod_eq_zero (hP (Finset.mem_union_left _ hq)) ?_
    rw [keptPrimeCoordinate, ite_eq_left hq, keptPrimeCoordinate, ite_eq_left hu,
      tuple_prime_coordinate_eq hr hi, tuple_prime_coordinate_eq hs hj]
    exact ite_eq_right hij

/-- The inner double sum over actual divisor subsets factors into the
local sums of Maynard's equation (9.5). The ambient prime set is the union
of the prime supports of the two input products. -/
public theorem sum_selected_prime_pairs_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {r s : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) (hs : Squarefree (∏ i, s i)) :
    let P := (∏ i, r i).primeFactors ∪ (∏ i, s i).primeFactors
    (∑ Q ∈ (∏ i, r i).primeFactors.powerset,
        ∑ U ∈ (∏ i, s i).primeFactors.powerset, selectedPrimePairProd r s Q U) =
      ∏ p : ↥P,
        ∑ d ∈ ({none, tuplePrimeCoordinate r p.val} : Finset (Option ι)),
          ∑ e ∈ ({none, tuplePrimeCoordinate s p.val} : Finset (Option ι)),
            maynardLocalPair p.val d e := by
  classical
  intro P
  have hrP : (∏ i, r i).primeFactors ⊆ P := Finset.subset_union_left
  have hsP : (∏ i, s i).primeFactors ⊆ P := Finset.subset_union_right
  calc
    _ =
        ∑ Q ∈ (∏ i, r i).primeFactors.powerset,
          ∑ U ∈ (∏ i, s i).primeFactors.powerset,
            ∏ p : ↥P,
              maynardLocalPair p.val (keptPrimeCoordinate r Q p.val)
                (keptPrimeCoordinate s U p.val) :=
      Finset.sum_congr rfl fun Q hQ ↦
        Finset.sum_congr rfl fun U hU ↦
          selected_prime_pair_eq_prod hr hs (Finset.mem_powerset.mp hQ) (Finset.mem_powerset.mp hU)
            (Finset.union_subset ((Finset.mem_powerset.mp hQ).trans hrP)
              ((Finset.mem_powerset.mp hU).trans hsP))
    _ =
        ∑ Q ∈ (∏ i, r i).primeFactors.powerset,
          ∑
            e ∈
              Fintype.piFinset
                (fun p : ↥P ↦ ({none, tuplePrimeCoordinate s p.val} : Finset (Option ι))),
            ∏ p : ↥P, maynardLocalPair p.val (keptPrimeCoordinate r Q p.val) (e p) :=
      Finset.sum_congr rfl fun Q _ ↦
        sum_prime_coordinate_choices hs hsP
          (fun e ↦ ∏ p : ↥P, maynardLocalPair p.val (keptPrimeCoordinate r Q p.val) (e p))
    _ = _ :=
      (sum_prime_coordinate_choices hr hrP
            (fun d ↦
              ∑
                e ∈
                  Fintype.piFinset
                    (fun p : ↥P ↦ ({none, tuplePrimeCoordinate s p.val} : Finset (Option ι))),
                ∏ p : ↥P, maynardLocalPair p.val (d p) (e p))).trans
        (sum_maynard_local_pairs Subtype.val (fun p : ↥P ↦ tuplePrimeCoordinate r p.val)
          (fun p ↦ tuplePrimeCoordinate s p.val))

/-- Equal total prime support is necessary for a nonzero inner sum.
The local sum at a prime occurring on only one side vanishes. -/
public theorem sum_selected_prime_pairs_zero {ι : Type*} [Fintype ι] {r s : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) (hs : Squarefree (∏ i, s i))
    (hne : (∏ i, r i).primeFactors ≠ (∏ i, s i).primeFactors) :
    (∑ Q ∈ (∏ i, r i).primeFactors.powerset,
        ∑ U ∈ (∏ i, s i).primeFactors.powerset, selectedPrimePairProd r s Q U) =
      0 := by
  classical
  rw [sum_selected_prime_pairs_prod hr hs]
  obtain ⟨p, hp⟩ := not_forall.mp fun h ↦ hne (Finset.ext h)
  have hp' : p ∈ (∏ i, r i).primeFactors ∪ (∏ i, s i).primeFactors := by
    by_contra h
    simp only [Finset.mem_union, not_or] at h
    exact hp (iff_of_false h.1 h.2)
  let j : ↥((∏ i, r i).primeFactors ∪ (∏ i, s i).primeFactors) := ⟨p, hp'⟩
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [maynard_local_pair_sum]
  change
    (match tuplePrimeCoordinate r p, tuplePrimeCoordinate s p with
      | none, none => (1 : ℝ)
      | none, some _ | some _, none => 0
      | some i, some j => if i = j then (p : ℝ) - 1 else -1) =
      0
  have hn : ¬(tuplePrimeCoordinate r p ≠ none ↔ tuplePrimeCoordinate s p ≠ none) := fun h ↦
    hp
      ((tuple_prime_coordinate_ne_none hr).symm.trans (h.trans (tuple_prime_coordinate_ne_none hs)))
  generalize tuplePrimeCoordinate r p = i at *
  generalize tuplePrimeCoordinate s p = k at *
  cases i <;> cases k
  · exact (hn Iff.rfl).elim
  · rfl
  · rfl
  · exact (hn (iff_of_true (Option.some_ne_none _) (Option.some_ne_none _))).elim

/-- The local expansion written as a product over a finset of natural primes. -/
public theorem sum_selected_prime_pairs_finset {ι : Type*} [Fintype ι] [DecidableEq ι] {r s : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) (hs : Squarefree (∏ i, s i)) :
    (∑ Q ∈ (∏ i, r i).primeFactors.powerset,
        ∑ U ∈ (∏ i, s i).primeFactors.powerset, selectedPrimePairProd r s Q U) =
      ∏ p ∈ (∏ i, r i).primeFactors ∪ (∏ i, s i).primeFactors,
        ∑ d ∈ ({none, tuplePrimeCoordinate r p} : Finset (Option ι)),
          ∑ e ∈ ({none, tuplePrimeCoordinate s p} : Finset (Option ι)), maynardLocalPair p d e := by
  let P := (∏ i, r i).primeFactors ∪ (∏ i, s i).primeFactors
  let f (p : ℕ) :=
    ∑ d ∈ ({none, tuplePrimeCoordinate r p} : Finset (Option ι)),
      ∑ e ∈ ({none, tuplePrimeCoordinate s p} : Finset (Option ι)), maynardLocalPair p d e
  change _ = ∏ p ∈ P, f p
  rw [← Finset.prod_coe_sort P f]
  exact sum_selected_prime_pairs_prod hr hs

private theorem affine_input_sqfree {ι : Type*} [Fintype ι] {A B t : ι → ℕ} {W R : ℕ}
    (ht : t ∈ maynardAffineInput A B W R) : Squarefree (∏ i, t i) := by
  classical exact (Finset.mem_filter.mp ht).2.1

/-- Factor each pair of divisor sums for an arbitrary seed profile into
the local contributions of the primes of the two input products. -/
public theorem maynard_param_main_euler_prod_of_profile {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (W v R Y : ℕ) (y : (ι → ℕ) → ℝ) :
    let S := maynardAffineInput A B W R
    let D := maynardDivisorTuples S R
    let coeff :=
      maynardTupleCoeff (maynardAffineInput A B W R) (affineSieveRootCount Finset.univ A B) y
    let ω := affineSieveRootCount Finset.univ A B
    (∑ d ∈ D,
        ∑ e ∈ D,
          coeff d * coeff e *
            ((tuplePairRoot Finset.univ A B d e W v).elim 0
              (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))) =
      ∑ r ∈ S,
        (y r / sieveLocalDenom ω (∏ i, r i)) *
          ∑ s ∈ S,
            (y s / sieveLocalDenom ω (∏ i, s i)) *
              ((Y : ℝ) / W *
                ∏ p ∈ (∏ i, r i).primeFactors ∪ (∏ i, s i).primeFactors,
                  ∑ d ∈ ({none, tuplePrimeCoordinate r p} : Finset (Option ι)),
                    ∑ e ∈ ({none, tuplePrimeCoordinate s p} : Finset (Option ι)),
                      maynardLocalPair p d e) := by
  intro S D coeff ω
  rw [maynard_param_main_prime_subsets_of_profile A B W v R Y y]
  refine
    Finset.sum_congr rfl fun r hr ↦ congrArg (fun x : ℝ ↦ y r / sieveLocalDenom ω (∏ i, r i) * x) ?_
  refine
    Finset.sum_congr rfl fun s hs ↦
      congrArg (fun x : ℝ ↦ y s / sieveLocalDenom ω (∏ i, s i) * ((Y : ℝ) / W * x)) ?_
  exact
    sum_selected_prime_pairs_finset (r := r) (s := s)
      (affine_input_sqfree (A := A) (B := B) (W := W) (R := R) hr)
      (affine_input_sqfree (A := A) (B := B) (W := W) (R := R) hs)

/-- Apply the local-factor expansion to the concrete Maynard profile. -/
public theorem maynard_param_main_euler_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W v R Y : ℕ) :
    let S := maynardAffineInput A B W R
    let D := maynardDivisorTuples S R
    let coeff := maynardAffineCoeff A B W R
    let y (r : ι → ℕ) := maynardProfile (fun i ↦ Real.log (r i) / Real.log R)
    let ω := affineSieveRootCount Finset.univ A B
    (∑ d ∈ D,
        ∑ e ∈ D,
          coeff d * coeff e *
            ((tuplePairRoot Finset.univ A B d e W v).elim 0
              (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))) =
      ∑ r ∈ S,
        (y r / sieveLocalDenom ω (∏ i, r i)) *
          ∑ s ∈ S,
            (y s / sieveLocalDenom ω (∏ i, s i)) *
              ((Y : ℝ) / W *
                ∏ p ∈ (∏ i, r i).primeFactors ∪ (∏ i, s i).primeFactors,
                  ∑ d ∈ ({none, tuplePrimeCoordinate r p} : Finset (Option ι)),
                    ∑ e ∈ ({none, tuplePrimeCoordinate s p} : Finset (Option ι)),
                      maynardLocalPair p d e) := by
  simpa only [maynardAffineCoeff] using
    maynard_param_main_euler_prod_of_profile A B W v R Y
      (fun r ↦ maynardProfile (fun i ↦ Real.log (r i) / Real.log R))

end PseudoPrime.AnalyticNumberTheory.AGP
