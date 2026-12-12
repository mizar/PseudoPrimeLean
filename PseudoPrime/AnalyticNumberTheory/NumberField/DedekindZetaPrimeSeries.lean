/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.NumberField.DedekindZetaConvergence
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finsupp.Multiset

/-! # Prime factorization of the Dedekind zeta series -/

public section

namespace PseudoPrime.AnalyticNumberTheory.NumberField

/-- Prime elements of the monoid of integral ideals. These are exactly the nonzero prime ideals
of a Dedekind domain. They index the local factors of its zeta function. -/
abbrev IntegralIdealPrime (K : Type) [Field K] [NumberField K] :=
  { P : Ideal (NumberField.RingOfIntegers K) // Prime P }

/-- The product of prime ideals is a nonzero integral ideal. -/
private noncomputable def primeIdealMultisetProd (K : Type) [Field K] [NumberField K]
    (m : Multiset (IntegralIdealPrime K)) :
    nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)) :=
  ⟨(m.map Subtype.val).prod,
    mem_nonZeroDivisors_iff_ne_zero.mpr
      (Multiset.prod_ne_zero_of_prime (m.map Subtype.val)
        (by
          intro I h
          obtain ⟨P, _, rfl⟩ := Multiset.mem_map.mp h
          exact P.property))⟩

/-- Recovering the normalized factors of a product of prime ideals recovers the input multiset. -/
private theorem primeIdealMultisetProd_factors (K : Type) [Field K] [NumberField K]
    (m : Multiset (IntegralIdealPrime K)) :
    UniqueFactorizationMonoid.normalizedFactors (primeIdealMultisetProd K m).val =
      m.map Subtype.val := by
  apply UniqueFactorizationMonoid.normalizedFactors_prod_of_prime
  intro I h
  obtain ⟨P, _, rfl⟩ := Multiset.mem_map.mp h
  exact P.property

/-- The unique factorization of a nonzero ideal identifies it with a multiset of prime ideals.
Multiplication is the forward map. -/
noncomputable def primeIdealMultisetEquiv (K : Type) [Field K] [NumberField K] :
    Multiset (IntegralIdealPrime K) ≃ nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)) :=
  Equiv.ofBijective (primeIdealMultisetProd K)
    (by
      constructor
      · intro a b h
        apply Multiset.map_injective Subtype.val_injective
        rw [← primeIdealMultisetProd_factors K a, ← primeIdealMultisetProd_factors K b, h]
      · intro I
        let m := UniqueFactorizationMonoid.normalizedFactors I.val
        refine
          ⟨m.attach.map
              (fun P ↦ ⟨P.val, UniqueFactorizationMonoid.prime_of_normalized_factor _ P.property⟩),
            ?_⟩
        apply Subtype.ext
        change (Multiset.map Subtype.val (Multiset.map _ m.attach)).prod = I.val
        rw [Multiset.map_map]
        change (m.attach.map Subtype.val).prod = I.val
        rw [Multiset.attach_map_val]
        exact
          associated_iff_eq.mp
            (UniqueFactorizationMonoid.prod_normalizedFactors
              (mem_nonZeroDivisors_iff_ne_zero.mp I.property)))

/-- Interpret a nonzero prime ideal as an element of the monoid of nonzero ideals. -/
private def primeToNonzero (K : Type) [Field K] [NumberField K] (P : IntegralIdealPrime K) :
    nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)) :=
  ⟨P.val, mem_nonZeroDivisors_iff_ne_zero.mpr P.property.ne_zero⟩

/-- The prime multiset equivalence evaluates to the product of its prime ideals in the
nonzero ideal monoid. This supplies the multiplication law for the series summand. -/
private theorem primeIdealMultisetEquiv_eq_prod (K : Type) [Field K] [NumberField K]
    (m : Multiset (IntegralIdealPrime K)) :
    primeIdealMultisetEquiv K m = (m.map (primeToNonzero K)).prod := by
  apply Subtype.ext
  change
    (m.map Subtype.val).prod =
      (nonZeroDivisors (Ideal (NumberField.RingOfIntegers K))).subtype
        (m.map (primeToNonzero K)).prod
  rw [map_multiset_prod, Multiset.map_map]
  rfl

/-- The factor of a prime ideal of absolute norm `N` in an individual zeta summand,
before summing the powers of that prime. -/
@[expose]
noncomputable def primeIdealZetaWeight (K : Type) [Field K] [NumberField K] (s : ℂ)
    (P : IntegralIdealPrime K) : ℂ :=
  (P.val.absNorm : ℂ) ^ (-s)

/-- The weight of an integral ideal is the product of the weights of its prime factors,
counted with multiplicity. This is the summand used in the geometric series expansion. -/
private theorem primeIdealMultiset_weight (K : Type) [Field K] [NumberField K] (s : ℂ)
    (m : Multiset (IntegralIdealPrime K)) :
    nonzeroIdealZetaWeight K s (primeIdealMultisetEquiv K m) =
      (m.map (primeIdealZetaWeight K s)).prod := by
  rw [primeIdealMultisetEquiv_eq_prod, map_multiset_prod, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun P _ ↦ ?_)
  exact nonzeroIdealZetaWeight_apply K s (primeToNonzero K P)

/-- The Dirichlet sum of multiplicative norm weights can be indexed by multisets of prime ideals.
This is the indexing needed to form a geometric series in each prime ideal. -/
theorem dedekindZeta_eq_tsum_prime_multisets (K : Type) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    NumberField.dedekindZeta K s =
      ∑' m : Multiset (IntegralIdealPrime K), (m.map (primeIdealZetaWeight K s)).prod := by
  rw [dedekindZeta_eq_tsum_nonzero_ideals K hs, ←
    (primeIdealMultisetEquiv K).tsum_eq (nonzeroIdealZetaWeight K s)]
  exact tsum_congr (primeIdealMultiset_weight K s)

/-- On the domain of absolute convergence, a prime ideal weight has norm less than one.
Its absolute ideal norm is an integer greater than one, and the real exponent is negative. -/
theorem norm_primeIdealZetaWeight_lt_one (K : Type) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) (P : IntegralIdealPrime K) : ‖primeIdealZetaWeight K s P‖ < 1 := by
  have hn : 0 < P.val.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors (primeToNonzero K P)
  have hne : P.val.absNorm ≠ 1 := fun h ↦
    P.property.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
  have hN : 1 < P.val.absNorm := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hn.ne', hne⟩
  rw [primeIdealZetaWeight, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
  exact
    Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hN)
      (neg_neg_of_pos (zero_lt_one.trans hs))

/-- Summing all powers of a single prime ideal gives its local Dedekind Euler factor. -/
theorem hasSum_primeIdealZetaWeight_pow (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re)
    (P : IntegralIdealPrime K) :
    HasSum (fun n : ℕ ↦ primeIdealZetaWeight K s P ^ n) (1 - primeIdealZetaWeight K s P)⁻¹ :=
  hasSum_geometric_of_norm_lt_one (norm_primeIdealZetaWeight_lt_one K hs P)

/-- The series over prime multisets is summable. This controls regrouping by the finite set
of prime ideals which occur in a multiset. -/
theorem summable_primeIdealMultiset_weight (K : Type) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    Summable (fun m : Multiset (IntegralIdealPrime K) ↦ (m.map (primeIdealZetaWeight K s)).prod) :=
  ((primeIdealMultisetEquiv K).summable_iff.mpr (summable_nonzeroIdealZetaWeight K hs)).congr
    (primeIdealMultiset_weight K s)

/-- Group the absolutely convergent zeta series by the exact finite support of each
prime multiset. The fiber at a finite set contains the strictly positive multiplicities
of its primes. Evaluating these fibers gives the expansion of the Euler product. -/
theorem dedekindZeta_eq_tsum_prime_supports (K : Type) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    letI := Classical.decEq (IntegralIdealPrime K)
    NumberField.dedekindZeta K s =
      ∑' t : Finset (IntegralIdealPrime K),
        ∑' m : { m : Multiset (IntegralIdealPrime K) // m.toFinset = t },
          t.prod (fun P ↦ primeIdealZetaWeight K s P ^ m.val.count P) := by
  classical
  let _ : DecidableEq (IntegralIdealPrime K) := Classical.decEq _
  let f := fun m : Multiset (IntegralIdealPrime K) ↦ (m.map (primeIdealZetaWeight K s)).prod
  let e := Equiv.sigmaFiberEquiv (Multiset.toFinset (α := IntegralIdealPrime K))
  have hf := summable_primeIdealMultiset_weight K hs
  rw [dedekindZeta_eq_tsum_prime_multisets K hs, ← e.tsum_eq f]
  change (∑' a, (f ∘ e) a) = _
  rw [(e.summable_iff.mpr hf).tsum_sigma' (fun t ↦ hf.subtype (fun m ↦ m.toFinset = t))]
  apply tsum_congr
  intro t
  change (∑' m : { m : Multiset (IntegralIdealPrime K) // m.toFinset = t }, f m.val) = _
  apply tsum_congr
  intro m
  change (m.val.map (primeIdealZetaWeight K s)).prod = _
  rw [Finset.prod_multiset_map_count, m.property]

/-- Build the multiset whose multiplicity at each point of `t` is one plus the given index. -/
private noncomputable def positiveMultiplicityMultiset {ι : Type} [DecidableEq ι] (t : Finset ι)
    (n : t → ℕ) : Multiset ι :=
  (Finsupp.equivFunOnFinite.symm (fun i : t ↦ n i + 1)).extendDomain.toMultiset

/-- The multiplicities of the constructed multiset are positive on `t` and zero elsewhere. -/
private theorem count_positiveMultiplicity {ι : Type} [DecidableEq ι] (t : Finset ι) (n : t → ℕ)
    (i : ι) :
    (positiveMultiplicityMultiset t n).count i = if hi : i ∈ t then n ⟨i, hi⟩ + 1 else 0 := by
  unfold positiveMultiplicityMultiset
  rw [Finsupp.count_toMultiset, Finsupp.extendDomain_apply]
  split <;> rfl

/-- A multiset of exact support `t` is determined by independent positive multiplicities.
Subtracting one from each multiplicity gives a function to the natural numbers. -/
private noncomputable def exactSupportEquiv {ι : Type} [DecidableEq ι] (t : Finset ι) :
    { m : Multiset ι // m.toFinset = t } ≃ (t → ℕ)
    where
  toFun m i := m.val.count i.val - 1
  invFun n :=
    ⟨positiveMultiplicityMultiset t n, by
      ext i
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, count_positiveMultiplicity]
      by_cases hi : i ∈ t
      · exact
          iff_of_true
            (by
              rw [dite_eq_left hi]; exact Nat.zero_lt_succ _)
            hi
      · exact
          iff_of_false
            (by
              rw [dite_eq_right hi]; exact (lt_irrefl 0))
            hi⟩
  left_inv m := by
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro i
    change (positiveMultiplicityMultiset t (fun j ↦ m.val.count j.val - 1)).count i = m.val.count i
    rw [count_positiveMultiplicity]
    by_cases hi : i ∈ t
    · rw [dite_eq_left hi, Nat.sub_add_cancel]
      exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (m.property.symm ▸ hi))
    · rw [dite_eq_right hi, Multiset.count_eq_zero.mpr]
      exact fun h ↦ hi (m.property ▸ Multiset.mem_toFinset.mpr h)
  right_inv n := by
    funext i
    change (positiveMultiplicityMultiset t n).count i.val - 1 = n i
    rw [count_positiveMultiplicity, dite_eq_left i.property, Nat.add_sub_cancel]

/-- The product of summable series over a finite set equals the series over the independent
indices. This is the finite product step in evaluating an exact-support fiber. -/
private theorem hasSum_finset_choices {ι : Type} (t : Finset ι) (f : ι → ℕ → ℂ) (L : ι → ℂ)
    (hf : ∀ i ∈ t, HasSum (f i) (L i)) :
    HasSum (fun n : (∀ i ∈ t, ℕ) ↦ t.attach.prod (fun i ↦ f i.val (n i.val i.property)))
      (t.prod L) := by
  classical
    induction t using Finset.induction_on with
  | empty =>
    have : Unique (∀ i ∈ (∅ : Finset ι), ℕ) :=
      ⟨⟨fun i hi ↦ (Finset.notMem_empty i hi).elim⟩, fun n ↦
        funext fun i ↦ funext fun hi ↦ (Finset.notMem_empty i hi).elim⟩
    simpa only [Finset.attach_empty, Finset.prod_empty, Fintype.sum_unique] using
      (hasSum_fintype (fun _ : (∀ i ∈ (∅ : Finset ι), ℕ) ↦ (1 : ℂ)))
  | @insert a t ha ih =>
    let e := Finset.insertPiProdEquiv (s := t) (fun _ : ι ↦ ℕ) ha
    have haSum := hf a (Finset.mem_insert_self a t)
    have htSum := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hp :=
      haSum.mul htSum (summable_mul_of_summable_norm haSum.summable.norm htSum.summable.norm)
    rw [Finset.prod_insert ha]
    refine (e.hasSum_iff.mpr hp).congr_fun fun n ↦ ?_
    change
      _ =
        f a (n a (Finset.mem_insert_self a t)) *
          t.attach.prod (fun i ↦ f i.val (n i.val (Finset.mem_insert_of_mem i.property)))
    let w := fun i ↦ if hi : i ∈ insert a t then f i (n i hi) else 1
    calc
      _ = (insert a t).prod w := by
        rw [← Finset.prod_attach (insert a t) w]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [w]
        rw [dite_eq_left i.property]
      _ = w a * t.prod w := Finset.prod_insert ha
      _ = _ := by
        rw [← Finset.prod_attach t w]
        congr 1
        · exact dite_eq_left (Finset.mem_insert_self a t)
        · exact Finset.prod_congr rfl fun i _ ↦ dite_eq_left (Finset.mem_insert_of_mem i.property)

/-- The sum of strictly positive powers of a prime weight, used for a prime that
occurs in the support of a multiset. -/
private theorem hasSum_primeIdealZetaWeight_pos (K : Type) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) (P : IntegralIdealPrime K) :
    HasSum (fun n : ℕ ↦ primeIdealZetaWeight K s P ^ (n + 1))
      (primeIdealZetaWeight K s P * (1 - primeIdealZetaWeight K s P)⁻¹) := by
  exact
    ((hasSum_primeIdealZetaWeight_pow K hs P).mul_left _).congr_fun
      (fun n ↦ pow_succ' (primeIdealZetaWeight K s P) n)

/-- The zeta terms on a fixed support sum to the product of the positive-power sums. -/
private theorem hasSum_prime_support (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re)
    [DecidableEq (IntegralIdealPrime K)] (t : Finset (IntegralIdealPrime K)) :
    HasSum
      (fun m : { m : Multiset (IntegralIdealPrime K) // m.toFinset = t } ↦
        (m.val.map (primeIdealZetaWeight K s)).prod)
      (t.prod (fun P ↦ primeIdealZetaWeight K s P * (1 - primeIdealZetaWeight K s P)⁻¹)) := by
  let e := exactSupportEquiv t
  let ep :=
    e.trans
      { toFun := fun n i hi ↦ n ⟨i, hi⟩
        invFun := fun n i ↦ n i.val i.property
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have h := hasSum_finset_choices t _ _ (fun P _ ↦ hasSum_primeIdealZetaWeight_pos K hs P)
  refine (ep.hasSum_iff.mpr h).congr_fun fun m ↦ ?_
  rw [Finset.prod_multiset_map_count, m.property, ← Finset.prod_attach]
  refine
    Finset.prod_congr rfl fun P _ ↦ congrArg (fun n : ℕ ↦ primeIdealZetaWeight K s P.val ^ n) ?_
  change m.val.count P.val = m.val.count P.val - 1 + 1
  exact
    (Nat.sub_add_cancel
        (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (m.property.symm ▸ P.property)))).symm

/-- Adding the empty power to the positive-power sum gives the ordinary geometric factor. -/
private theorem one_add_primeIdealZetaFactor (K : Type) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) (P : IntegralIdealPrime K) :
    1 + primeIdealZetaWeight K s P * (1 - primeIdealZetaWeight K s P)⁻¹ =
      (1 - primeIdealZetaWeight K s P)⁻¹ := by
  let z := primeIdealZetaWeight K s P
  have hz : 1 - z ≠ 0 := by
    intro h
    have hn := norm_primeIdealZetaWeight_lt_one K hs P
    change ‖z‖ < 1 at hn
    rw [(sub_eq_zero.mp h).symm, norm_one] at hn
    exact (lt_irrefl 1) hn
  change 1 + z * (1 - z)⁻¹ = (1 - z)⁻¹
  calc
    _ = ((1 - z) + z) * (1 - z)⁻¹ := by rw [add_mul, mul_inv_cancel₀ hz]
    _ = _ := by rw [sub_add_cancel, one_mul]

/-- The Euler product of the Dedekind zeta function over all nonzero prime ideals converges
to the zeta value for `1 < s.re`. Group the absolutely convergent series by exact support
and sum the positive multiplicities independently at each prime. -/
theorem hasProd_dedekindZeta (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P ↦ (1 - primeIdealZetaWeight K s P)⁻¹) (NumberField.dedekindZeta K s) := by
  classical
  let e := Equiv.sigmaFiberEquiv (Multiset.toFinset (α := IntegralIdealPrime K))
  have h :
    HasSum (fun m : Multiset (IntegralIdealPrime K) ↦ (m.map (primeIdealZetaWeight K s)).prod)
      (NumberField.dedekindZeta K s) := by
    rw [dedekindZeta_eq_tsum_prime_multisets K hs]
    exact (summable_primeIdealMultiset_weight K hs).hasSum
  have hp := hasProd_one_add_of_hasSum_prod ((e.hasSum_iff.mpr h).sigma (hasSum_prime_support K hs))
  exact hp.congr_fun (fun P ↦ (one_add_primeIdealZetaFactor K hs P).symm)

end PseudoPrime.AnalyticNumberTheory.NumberField
