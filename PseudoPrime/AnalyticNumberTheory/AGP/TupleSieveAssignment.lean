/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSievePrimeSubsets

/-! # Fixed-product rows in the Selberg parameter main term -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The indices eligible to receive a prime. An index is eligible if it is
the designated representative of some root residue modulo that prime. -/
@[expose] public noncomputable def sievePrimeChoices {ι : Type*} (I : Finset ι)
    (A B : ι → ℕ) (p : ℕ) : Finset ι := by
  classical
  exact I.filter fun i ↦ ∃ u ∈ Finset.range p,
    sieveRootIndex I (fun j t ↦ A j * t + B j) p u = some i

/-- A selected index really belongs to the family and its form vanishes
at the specified residue. -/
public theorem sieve_root_index_spec {ι : Type*} {I : Finset ι} {L : ι → ℕ → ℕ}
    {p u : ℕ} {i : ι} (h : sieveRootIndex I L p u = some i) : i ∈ I ∧ p ∣ L i u := by
  classical
  by_cases h' : ∃ j ∈ I, p ∣ L j u
  · rw [sieveRootIndex, dite_eq_left h'] at h
    exact Option.some.inj h ▸ h'.choose_spec
  · rw [sieveRootIndex, dite_eq_right h'] at h
    exact (Option.some_ne_none i h.symm).elim

/-- The eligible indices are in bijection with the root residues.
A primitive form has at most one root, so the choice of representative
identifies one index per root. -/
public theorem sieve_prime_choices_card {ι : Type*} (I : Finset ι)
    (A B : ι → ℕ) {p : ℕ} (hp : p.Prime) (hAB : ∀ i ∈ I, (A i).Coprime (B i)) :
    (sievePrimeChoices I A B p).card = affineSieveRootCount I A B p := by
  classical
  let U := (Finset.range p).filter fun u ↦ ∃ i ∈ I, p ∣ A i * u + B i
  let f := sieveRootIndex I (fun i t ↦ A i * t + B i) p
  have hinj : Set.InjOn f (↑U : Set ℕ) := by
    intro u hu v hv h
    obtain ⟨i, hi, hru, hui⟩ := sieve_root_index_exists (I := I)
      (L := fun i t ↦ A i * t + B i) (Finset.mem_filter.mp hu).2
    have hrv := (sieve_root_index_spec (h.symm.trans hui)).2
    exact affine_root_unique hp (hAB i hi)
      (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hv).1) hru hrv
  have himg : U.image f = (sievePrimeChoices I A B p).image Option.some := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, hux⟩
      obtain ⟨i, hi, _, hui⟩ := sieve_root_index_exists (I := I)
        (L := fun i t ↦ A i * t + B i) (Finset.mem_filter.mp hu).2
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, u, (Finset.mem_filter.mp hu).1, hui⟩, hui.symm.trans hux⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hi', u, hu, hui⟩ := Finset.mem_filter.mp hi
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, i, hi', (sieve_root_index_spec hui).2⟩, hui⟩
  change _ = U.card
  rw [← Finset.card_image_of_injective (sievePrimeChoices I A B p) (fun _ _ h ↦ Option.some.inj h),
    ← himg, Finset.card_image_of_injOn hinj]

/-- On any fixed product, the coordinate of a prime in an admissible input
is one of the eligible indices. This extracts the local choice from the
support used by the concrete Maynard coefficients. -/
public theorem maynard_input_prime_choice {ι : Type*} [Fintype ι]
    {A B r : ι → ℕ} {W R p : ℕ} {i : ι} (hr : r ∈ maynardAffineInput A B W R)
    (hi : p ∈ (r i).primeFactors) : i ∈ sievePrimeChoices Finset.univ A B p := by
  classical
  have hp := (Nat.mem_primeFactors.mp hi).1
  have hA : (A i).Coprime p := (((Finset.mem_filter.mp hr).2.2.2.2 i).2.1).symm.of_dvd_right
    (Nat.dvd_of_mem_primeFactors hi)
  obtain ⟨u, hu⟩ := affine_root_exists (B := B i) hp.ne_zero hA
  have hm : u % p ≡ u [MOD p] := Nat.mod_modEq u p
  have hu' := Nat.modEq_zero_iff_dvd.mp (((hm.mul_left (A i)).add_right (B i)).trans
    (Nat.modEq_zero_iff_dvd.mpr hu))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u % p, Finset.mem_range.mpr (Nat.mod_lt u hp.pos),
    ((Finset.mem_filter.mp hr).2.2.2.2 i).2.2 p hi _
      (Finset.mem_range.mpr (Nat.mod_lt u hp.pos)) hu'⟩

/-- The local signed factor on a fixed prime support. It is `p-1`
for two equal coordinate choices and `-1` otherwise. -/
@[expose] public noncomputable def sieveAssignmentFactor {ι : Type*} (p : ℕ) (i j : ι) : ℝ := by
  classical
  exact if i = j then (p : ℝ) - 1 else -1

/-- Summing the local factor over all possible coordinates gives the local
denominator `p - ω(p)` when the original coordinate is eligible. -/
public theorem sieve_assignment_factor_sum {ι : Type*} (J : Finset ι) {i : ι}
    (hi : i ∈ J) (p : ℕ) :
    (∑ j ∈ J, sieveAssignmentFactor p i j) = (p : ℝ) - J.card := by
  classical
  have hf (j : ι) : sieveAssignmentFactor p i j = (if j = i then (p : ℝ) else 0) - 1 := by
    by_cases h : j = i
    · rw [sieveAssignmentFactor, h, ite_eq_left rfl, ite_eq_left rfl]
    · rw [sieveAssignmentFactor, ite_eq_right (Ne.symm h), ite_eq_right h, zero_sub]
  simp only [hf, Finset.sum_sub_distrib, Finset.sum_ite_eq', hi, ite_true, Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-- The absolute local row sum is `p + ω(p) - 2`. This factor controls the
change of the sampled profile under reassignment of selected primes. -/
public theorem sieve_assignment_abs_sum {ι : Type*} (J : Finset ι) {i : ι}
    (hi : i ∈ J) {p : ℕ} (hp : 1 ≤ p) :
    (∑ j ∈ J, |sieveAssignmentFactor p i j|) = (p : ℝ) + J.card - 2 := by
  classical
  have hf (j : ι) : |sieveAssignmentFactor p i j| = (if j = i then (p : ℝ) - 2 else 0) + 1 := by
    by_cases h : j = i
    · rw [sieveAssignmentFactor, h, ite_eq_left rfl, ite_eq_left rfl,
        abs_of_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hp))]
      ring
    · rw [sieveAssignmentFactor, ite_eq_right (Ne.symm h), ite_eq_right h, zero_add,
        abs_neg, abs_one]
  simp only [hf, Finset.sum_add_distrib, Finset.sum_ite_eq', hi, ite_true, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  ring

/-- Marking a prime that changes coordinate removes the diagonal
contribution of its local row. Every remaining choice costs one. -/
public theorem sieve_assignment_moved_sum {ι : Type*} [DecidableEq ι] (J : Finset ι) {i : ι}
    (hi : i ∈ J) (p : ℕ) :
    (∑ j ∈ J, if i = j then (0 : ℝ) else |sieveAssignmentFactor p i j|) = J.card - 1 := by
  have hf (j : ι) :
      (if i = j then (0 : ℝ) else |sieveAssignmentFactor p i j|) =
        1 - (if j = i then 1 else 0) := by
    by_cases h : j = i
    · rw [h, ite_eq_left rfl, ite_eq_left rfl, sub_self]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, sieveAssignmentFactor, ite_eq_right (Ne.symm h),
        sub_zero, abs_neg, abs_one]
  simp only [hf, Finset.sum_sub_distrib, Finset.sum_ite_eq', hi, ite_true, Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-- The signed row sum over all prime assignments factors as the product
of the local denominators. Replacing the profile at each variable
assignment by the original profile therefore collapses the row. -/
public theorem sieve_assignment_row_sum {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (J : κ → Finset ι) (p : κ → ℕ) (a : κ → ι) (ha : ∀ k, a k ∈ J k) :
    (∑ b ∈ Fintype.piFinset J, ∏ k, sieveAssignmentFactor (p k) (a k) (b k)) =
      ∏ k, ((p k : ℝ) - (J k).card) := by
  rw [← Finset.prod_univ_sum J (fun k b ↦ sieveAssignmentFactor (p k) (a k) b)]
  exact Finset.prod_congr rfl fun k _ ↦ sieve_assignment_factor_sum (J k) (ha k) (p k)

/-- The assignment error with a marked coordinate factors into the
absolute row sums away from that coordinate and the number of strict moves
at the marked coordinate. This is the local moment used with a logarithmic
bound on the variation of the sampled profile. -/
public theorem sieve_assignment_marked_sum {ι κ : Type*} [Fintype κ]
    [DecidableEq κ] [DecidableEq ι] (J : κ → Finset ι) (p : κ → ℕ) (a : κ → ι)
    (ha : ∀ k, a k ∈ J k) (hp : ∀ k, 1 ≤ p k) (j : κ) :
    (∑ b ∈ Fintype.piFinset J, if a j = b j then 0 else
      ∏ k, |sieveAssignmentFactor (p k) (a k) (b k)|) =
        ((J j).card - 1 : ℝ) * ∏ k ∈ Finset.univ.erase j, ((p k : ℝ) + (J k).card - 2) := by
  let f (k : κ) (i : ι) :=
    if k = j ∧ a k = i then (0 : ℝ) else |sieveAssignmentFactor (p k) (a k) i|
  have hb (b : κ → ι) : (if a j = b j then 0 else
      ∏ k, |sieveAssignmentFactor (p k) (a k) (b k)|) = ∏ k, f k (b k) := by
    by_cases hh : a j = b j
    · rw [ite_eq_left hh]
      exact (Finset.prod_eq_zero (f := fun k ↦ f k (b k)) (Finset.mem_univ j)
        (ite_eq_left (And.intro rfl hh))).symm
    · rw [ite_eq_right hh]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hn : ¬ (k = j ∧ a k = b k) := fun ⟨h, hab⟩ ↦ hh (h ▸ hab)
      exact (ite_eq_right hn).symm
  simp only [hb]
  rw [← Finset.prod_univ_sum J f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  congr 1
  · simpa only [f, and_true, true_and] using sieve_assignment_moved_sum (J j) (ha j) (p j)
  · exact Finset.prod_congr rfl fun k hk ↦ by
      simp only [f, (Finset.mem_erase.mp hk).1, false_and, ite_false]
      exact sieve_assignment_abs_sum (J k) (ha k) (hp k)

/-- Assign each prime in `P` to one coordinate and multiply the primes
assigned to each coordinate. -/
@[expose] public noncomputable def primeAssignmentTuple {ι : Type*} {P : Finset ℕ}
    (a : ↥P → ι) (i : ι) : ℕ := by
  classical
  exact ∏ p ∈ P.attach.filter (fun p ↦ a p = i), p.val

/-- The product of a reconstructed assignment is the product of all the
primes, since each prime appears in exactly one coordinate. -/
public theorem prime_assignment_prod {ι : Type*} [Fintype ι] {P : Finset ℕ} (a : ↥P → ι) :
    (∏ i, primeAssignmentTuple a i) = ∏ p ∈ P, p := by
  classical
  simp only [primeAssignmentTuple, Finset.prod_fiberwise P.attach a Subtype.val]
  exact Finset.prod_attach P (fun p : ℕ ↦ p)

/-- The prime support of a coordinate of the reconstructed tuple is its
assigned fibre. The source finset has distinct primes. -/
public theorem prime_assignment_mem_factors {ι : Type*} {P : Finset ℕ} (a : ↥P → ι)
    (hP : ∀ p ∈ P, p.Prime) {i : ι} {p : ℕ} :
    p ∈ (primeAssignmentTuple a i).primeFactors ↔ ∃ hp : p ∈ P, a ⟨p, hp⟩ = i := by
  classical
  let T := P.attach.filter fun q ↦ a q = i
  have hinj : Set.InjOn (Subtype.val : ↥P → ℕ) ↑T := fun _ _ _ _ h ↦ Subtype.ext h
  have ht : primeAssignmentTuple a i = ∏ q ∈ T.image Subtype.val, q := by
    change (∏ q ∈ T, (id : ℕ → ℕ) q.val) = ∏ q ∈ T.image Subtype.val, id q
    exact (Finset.prod_image hinj).symm
  rw [ht, Nat.primeFactors_prod (fun q h ↦
    hP q ((Finset.mem_image.mp h).choose_spec.2 ▸ (Finset.mem_image.mp h).choose.property)),
    Finset.mem_image]
  refine ⟨fun ⟨q, hq, h⟩ ↦ ?_, fun ⟨hp, ha⟩ ↦ ?_⟩
  · subst p
    exact ⟨q.property, (Finset.mem_filter.mp hq).2⟩
  · exact ⟨⟨p, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ha⟩, rfl⟩

/-- Rearranging the prime choices of an allowable total product still gives
an input tuple. The initial modulus, cutoff and large-prime constraints
depend only on the product, and each chosen coordinate satisfies the local
root and slope constraints. -/
public theorem maynard_input_of_assignment {ι : Type*} [Fintype ι]
    (A B : ι → ℕ) (hAB : ∀ i, (A i).Coprime (B i)) {W R n : ℕ}
    (hn : Squarefree n) (hnR : n ≤ R) (hW : W.Coprime n)
    (hp : ∀ p ∈ n.primeFactors, 2 * Fintype.card ι < p) {a : ↥n.primeFactors → ι}
    (ha : ∀ p, a p ∈ sievePrimeChoices Finset.univ A B p.val) :
    primeAssignmentTuple a ∈ maynardAffineInput A B W R := by
  classical
  let r := primeAssignmentTuple a
  have hprod : (∏ i, r i) = n := (prime_assignment_prod a).trans
    (Nat.prod_primeFactors_of_squarefree hn)
  have hdiv (i : ι) : r i ∣ n := hprod ▸ Finset.dvd_prod_of_mem r (Finset.mem_univ i)
  have hpos (i : ι) : 0 < r i := Nat.pos_of_dvd_of_pos (hdiv i) (Nat.pos_of_ne_zero hn.ne_zero)
  have hroot (i : ι) (p : ℕ) (hpi : p ∈ (r i).primeFactors) :
      ∃ u ∈ Finset.range p, sieveRootIndex Finset.univ (fun j t ↦ A j * t + B j) p u = some i := by
    obtain ⟨hp', hi'⟩ := (prime_assignment_mem_factors a
      (fun _ h ↦ (Nat.mem_primeFactors.mp h).1)).mp hpi
    have h : i ∈ sievePrimeChoices Finset.univ A B p := hi' ▸ ha ⟨p, hp'⟩
    exact (Finset.mem_filter.mp h).2
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
    (fun i ↦ Finset.mem_Icc.mpr ⟨hpos i, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn.ne_zero)
      (hdiv i)).trans hnR⟩), ?_⟩
  rw [hprod]
  refine ⟨hn, hnR, hp, fun i ↦ ⟨hW.of_dvd_right (hdiv i), ?_, ?_⟩⟩
  · refine Nat.coprime_of_dvd fun p hpp hpd hpa ↦ ?_
    have hpi := Nat.mem_primeFactors.mpr ⟨hpp, hpd, (hpos i).ne'⟩
    obtain ⟨u, _, hu⟩ := hroot i p hpi
    exact (hpp.coprime_iff_not_dvd.mp
      (affine_root_coprime_slope hpp (hAB i) (sieve_root_index_spec hu).2)) hpa
  · intro p hpi u hu hru
    obtain ⟨v, hv, hrv⟩ := hroot i p hpi
    have hu_eq := affine_root_unique (Nat.mem_primeFactors.mp hpi).1 (hAB i)
      (Finset.mem_range.mp hu) (Finset.mem_range.mp hv) hru (sieve_root_index_spec hrv).2
    exact hu_eq.symm ▸ hrv

/-- Recover one eligible coordinate assignment from an input tuple of
specified squarefree product, with the tuple itself recovered by multiplication. -/
public theorem maynard_input_assignment {ι : Type*} [Fintype ι]
    {A B s : ι → ℕ} {W R n : ℕ} (hs : s ∈ maynardAffineInput A B W R)
    (hn : Squarefree n) (hsn : (∏ i, s i) = n) :
    ∃ a : ↥n.primeFactors → ι,
      (∀ p, a p ∈ sievePrimeChoices Finset.univ A B p.val) ∧ primeAssignmentTuple a = s := by
  classical
  have hP : ∀ p ∈ n.primeFactors, p.Prime := fun _ h ↦ (Nat.mem_primeFactors.mp h).1
  have hss : Squarefree (∏ i, s i) := hsn ▸ hn
  have h0 (i : ι) := Finset.prod_ne_zero_iff.mp hss.ne_zero i (Finset.mem_univ i)
  have hrs (p : ↥n.primeFactors) : ∃ i, p.val ∈ (s i).primeFactors := by
    have h := (congrArg (fun m : ℕ ↦ p.val ∣ m) hsn).mpr
      (Nat.mem_primeFactors.mp p.property).2.1
    obtain ⟨i, _, hi⟩ := ((hP p p.property).prime.dvd_finsetProd_iff _).mp h
    exact ⟨i, Nat.mem_primeFactors.mpr ⟨hP p p.property, hi, h0 i⟩⟩
  let a (p : ↥n.primeFactors) := (hrs p).choose
  have hass (i : ι) : Squarefree (primeAssignmentTuple a i) :=
    hn.squarefree_of_dvd (by
      have h := Finset.dvd_prod_of_mem (primeAssignmentTuple a) (Finset.mem_univ i)
      rw [prime_assignment_prod a, Nat.prod_primeFactors_of_squarefree hn] at h
      exact h)
  refine ⟨a, (fun p ↦ maynard_input_prime_choice hs (hrs p).choose_spec), ?_⟩
  funext i
  rw [← Nat.prod_primeFactors_of_squarefree (hass i),
    ← Nat.prod_primeFactors_of_squarefree
      (hss.squarefree_of_dvd (Finset.dvd_prod_of_mem s (Finset.mem_univ i)))]
  congr 1
  ext p
  rw [prime_assignment_mem_factors a hP]
  refine ⟨fun ⟨hp', hi⟩ ↦ hi ▸ (hrs ⟨p, hp'⟩).choose_spec, fun hi ↦ ?_⟩
  have hp' : p ∈ n.primeFactors := hsn ▸ Nat.primeFactors_mono
    (Finset.dvd_prod_of_mem s (Finset.mem_univ i)) hss.ne_zero hi
  refine ⟨hp', Option.some.inj ?_⟩
  exact (tuple_prime_coordinate_eq hss (hrs ⟨p, hp'⟩).choose_spec).symm.trans
    (tuple_prime_coordinate_eq hss hi)

/-- The set of tuples of a given admissible product is enumerated by the
independent eligible choices for each prime of the product. This is the
finite reindexing that turns a fibre of the moment into an assignment sum. -/
public theorem sum_maynard_product_fibre {ι : Type*} [Fintype ι]
    (A B : ι → ℕ) (hAB : ∀ i, (A i).Coprime (B i)) {W R n : ℕ}
    (hn : Squarefree n) (hnR : n ≤ R) (hW : W.Coprime n)
    (hp : ∀ p ∈ n.primeFactors, 2 * Fintype.card ι < p) (f : (ι → ℕ) → ℝ) :
    (∑ s ∈ maynardAffineInput A B W R with (∏ i, s i) = n, f s) =
      ∑ a ∈ Fintype.piFinset (fun p : ↥n.primeFactors ↦
        sievePrimeChoices Finset.univ A B p.val), f (primeAssignmentTuple a) := by
  classical
  have hP : ∀ p ∈ n.primeFactors, p.Prime := fun _ h ↦ (Nat.mem_primeFactors.mp h).1
  symm
  refine Finset.sum_bij (fun a _ ↦ primeAssignmentTuple a)
    (fun a ha ↦ ?_) (fun a _ b _ hab ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  · exact Finset.mem_filter.mpr ⟨maynard_input_of_assignment A B hAB hn hnR hW hp
      (Fintype.mem_piFinset.mp ha),
      (prime_assignment_prod a).trans (Nat.prod_primeFactors_of_squarefree hn)⟩
  · funext p
    have h := (prime_assignment_mem_factors a hP).mpr ⟨p.property, rfl⟩
    rw [hab] at h
    obtain ⟨_, h'⟩ := (prime_assignment_mem_factors b hP).mp h
    exact h'.symm
  · obtain ⟨hs, hsn⟩ := Finset.mem_filter.mp hs
    obtain ⟨a, ha, h⟩ := maynard_input_assignment hs hn hsn
    exact ⟨a, Fintype.mem_piFinset.mpr ha, h⟩

/-- The local sum for two input tuples. For two assigned coordinates this
is the factor on their fixed-support fibre. The remaining cases record
whether a prime is absent from both or from only one tuple. -/
@[expose] public noncomputable def maynardPrimeRow {ι : Type*} (r s : ι → ℕ) (p : ℕ) : ℝ :=
  match tuplePrimeCoordinate r p, tuplePrimeCoordinate s p with
  | none, none => 1
  | none, some _ | some _, none => 0
  | some i, some j => sieveAssignmentFactor p i j

/-- The row factor agrees with the one-prime sum in the Euler product. -/
public theorem maynard_prime_row_eq {ι : Type*} [DecidableEq ι] (r s : ι → ℕ) (p : ℕ) :
    (∑ d ∈ ({none, tuplePrimeCoordinate r p} : Finset (Option ι)),
      ∑ e ∈ ({none, tuplePrimeCoordinate s p} : Finset (Option ι)), maynardLocalPair p d e) =
      maynardPrimeRow r s p := by
  rw [maynard_local_pair_sum, maynardPrimeRow]
  cases tuplePrimeCoordinate r p <;> cases tuplePrimeCoordinate s p
  · rfl
  · rfl
  · rfl
  · rename_i i j
    change (if i = j then (p : ℝ) - 1 else -1) = sieveAssignmentFactor p i j
    by_cases h : i = j
    · rw [ite_eq_left h, sieveAssignmentFactor, ite_eq_left h]
    · rw [ite_eq_right h, sieveAssignmentFactor, ite_eq_right h]

/-- The unweighted row of the actual Euler kernel on a fixed product is
exactly the local denominator. This is the term obtained by freezing the
profile on an input tuple while varying the prime assignments on the other side. -/
public theorem maynard_input_row_sum {ι : Type*} [Fintype ι]
    {A B r : ι → ℕ} {W R : ℕ} (hAB : ∀ i, (A i).Coprime (B i))
    (hr : r ∈ maynardAffineInput A B W R) :
    let n := ∏ i, r i
    (∑ s ∈ maynardAffineInput A B W R with (∏ i, s i) = n,
      ∏ p ∈ n.primeFactors, maynardPrimeRow r s p) =
      sieveLocalDenom (affineSieveRootCount Finset.univ A B) n := by
  classical
  intro n
  obtain ⟨_, hn, hnR, hp, hW⟩ := Finset.mem_filter.mp hr
  have hw : W.Coprime n := Nat.coprime_prod_right_iff.mpr fun i _ ↦ (hW i).1
  rw [sum_maynard_product_fibre A B hAB hn hnR hw hp]
  let J (p : ↥n.primeFactors) := sievePrimeChoices Finset.univ A B p.val
  have hP (p : ℕ) (hp' : p ∈ n.primeFactors) := (Nat.mem_primeFactors.mp hp').1
  have hrs (p : ↥n.primeFactors) : ∃ i, p.val ∈ (r i).primeFactors := by
    obtain ⟨i, _, hi⟩ := ((hP p p.property).prime.dvd_finsetProd_iff _).mp
      (Nat.dvd_of_mem_primeFactors p.property)
    exact ⟨i, Nat.mem_primeFactors.mpr ⟨hP p p.property, hi,
      Finset.prod_ne_zero_iff.mp hn.ne_zero i (Finset.mem_univ i)⟩⟩
  let a (p : ↥n.primeFactors) := (hrs p).choose
  calc
    _ = ∑ b ∈ Fintype.piFinset J, ∏ p : ↥n.primeFactors,
        sieveAssignmentFactor p.val (a p) (b p) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.prod_coe_sort n.primeFactors (maynardPrimeRow r (primeAssignmentTuple b))]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hb : Squarefree (∏ i, primeAssignmentTuple b i) := by
        rw [prime_assignment_prod b, Nat.prod_primeFactors_of_squarefree hn]
        exact hn
      rw [maynardPrimeRow, tuple_prime_coordinate_eq hn (hrs p).choose_spec,
        tuple_prime_coordinate_eq hb ((prime_assignment_mem_factors b hP).mpr ⟨p.property, rfl⟩)]
    _ = ∏ p : ↥n.primeFactors, ((p.val : ℝ) - (J p).card) :=
      sieve_assignment_row_sum J Subtype.val a (fun p ↦
        maynard_input_prime_choice hr (hrs p).choose_spec)
    _ = _ := by
      rw [Finset.prod_coe_sort n.primeFactors
        (fun p ↦ (p : ℝ) - (sievePrimeChoices Finset.univ A B p).card),
        sieveLocalDenom, Nat.cast_prod]
      exact Finset.prod_congr rfl fun p hp' ↦ by
        have hc := sieve_prime_choices_card Finset.univ A B (hP p hp') (fun i _ ↦ hAB i)
        have hω := affine_sieve_root_count_le Finset.univ A B (hP p hp') (fun i _ ↦ hAB i)
        rw [Finset.card_univ] at hω
        have hcard : Fintype.card ι ≤ 2 * Fintype.card ι :=
          Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
        have hle := hω.trans (hcard.trans (hp p hp').le)
        rw [hc, Nat.cast_sub hle]

/-- Split the weighted row at the reference input. The frozen profile
term has the exact local denominator. The remaining term contains a
difference of profiles on the same total product, as in (9.7). -/
public theorem maynard_input_row_split {ι : Type*} [Fintype ι]
    {A B r : ι → ℕ} {W R : ℕ} (hAB : ∀ i, (A i).Coprime (B i))
    (hr : r ∈ maynardAffineInput A B W R) (y : (ι → ℕ) → ℝ) :
    let n := ∏ i, r i
    let U := (maynardAffineInput A B W R).filter fun s ↦ (∏ i, s i) = n
    (∑ s ∈ U, y s * ∏ p ∈ n.primeFactors, maynardPrimeRow r s p) =
      y r * sieveLocalDenom (affineSieveRootCount Finset.univ A B) n +
        ∑ s ∈ U, (y s - y r) * ∏ p ∈ n.primeFactors, maynardPrimeRow r s p := by
  intro n U
  rw [← maynard_input_row_sum hAB hr, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [← add_mul]
    ring

/-- If profile variation is bounded by a sum of costs of moved primes,
the absolute error of freezing a row is bounded by the marked absolute
row sums. This retains the cost of the single marked prime separately. -/
public theorem sieve_assignment_profile_error {ι κ : Type*} [Fintype κ]
    [DecidableEq κ] [DecidableEq ι] (J : κ → Finset ι) (p : κ → ℕ) (a : κ → ι)
    (ha : ∀ k, a k ∈ J k) (hp : ∀ k, 1 ≤ p k) (y : (κ → ι) → ℝ) (cost : κ → ℝ)
    (hy : ∀ b ∈ Fintype.piFinset J, |y b - y a| ≤ ∑ j, if a j = b j then 0 else cost j) :
    |∑ b ∈ Fintype.piFinset J, (y b - y a) * ∏ k, sieveAssignmentFactor (p k) (a k) (b k)| ≤
      ∑ j, cost j * (((J j).card - 1 : ℝ) *
        ∏ k ∈ Finset.univ.erase j, ((p k : ℝ) + (J k).card - 2)) := by
  let K (b : κ → ι) := ∏ k, sieveAssignmentFactor (p k) (a k) (b k)
  change |∑ b ∈ Fintype.piFinset J, (y b - y a) * K b| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ b ∈ Fintype.piFinset J, (∑ j, if a j = b j then 0 else cost j) * |K b| := by
      refine Finset.sum_le_sum fun b hb ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hy b hb) (abs_nonneg _)
    _ = ∑ j, cost j * ∑ b ∈ Fintype.piFinset J, if a j = b j then 0 else |K b| := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split
      · rw [zero_mul, mul_zero]
      · rfl
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [K, Finset.abs_prod, sieve_assignment_marked_sum J p a ha hp j]

/-- The absolute row on a fixed squarefree input product has local
mass `q + ω(q) - 2` at every prime. This controls quadratic main terms
for profiles bounded in absolute value, including after fixing a root. -/
public theorem maynard_input_abs_row_sum {ι : Type*} [Fintype ι]
    {A B r : ι → ℕ} {W R : ℕ} (hAB : ∀ i, (A i).Coprime (B i))
    (hr : r ∈ maynardAffineInput A B W R) :
    let n := ∏ i, r i
    let ω := affineSieveRootCount Finset.univ A B
    (∑ s ∈ maynardAffineInput A B W R with (∏ i, s i) = n,
      |∏ p ∈ n.primeFactors, maynardPrimeRow r s p|) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) + ω p - 2) := by
  classical
  intro n ω
  obtain ⟨_, hn, hnR, hp, hW⟩ := Finset.mem_filter.mp hr
  have hw : W.Coprime n := Nat.coprime_prod_right_iff.mpr fun i _ ↦ (hW i).1
  obtain ⟨a, ha, hea⟩ := maynard_input_assignment hr hn (rfl : (∏ i, r i) = n)
  have hP (p : ℕ) (h : p ∈ n.primeFactors) := (Nat.mem_primeFactors.mp h).1
  let J (p : ↥n.primeFactors) := sievePrimeChoices Finset.univ A B p.val
  let g (p : ↥n.primeFactors) (j : ι) := |sieveAssignmentFactor p.val (a p) j|
  rw [sum_maynard_product_fibre A B hAB hn hnR hw hp]
  calc
    _ = ∑ b ∈ Fintype.piFinset J, ∏ p, g p (b p) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hb : Squarefree (∏ i, primeAssignmentTuple b i) := by
        rw [prime_assignment_prod b, Nat.prod_primeFactors_of_squarefree hn]
        exact hn
      rw [Finset.abs_prod, ← Finset.prod_coe_sort n.primeFactors
        (fun p ↦ |maynardPrimeRow r (primeAssignmentTuple b) p|)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hi : p.val ∈ (r (a p)).primeFactors := by
        rw [← hea]
        exact (prime_assignment_mem_factors a hP).mpr ⟨p.property, rfl⟩
      rw [maynardPrimeRow, tuple_prime_coordinate_eq hn hi,
        tuple_prime_coordinate_eq hb ((prime_assignment_mem_factors b hP).mpr ⟨p.property, rfl⟩)]
    _ = ∏ p : ↥n.primeFactors, ((p.val : ℝ) + ω p.val - 2) := by
      rw [← Finset.prod_univ_sum J g]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [sieve_assignment_abs_sum (J p) (ha p) (hP _ p.property).one_le,
        sieve_prime_choices_card Finset.univ A B (hP _ p.property) (fun i _ ↦ hAB i)]
    _ = _ := Finset.prod_coe_sort n.primeFactors (fun p ↦ (p : ℝ) + ω p - 2)

end PseudoPrime.AnalyticNumberTheory.AGP
