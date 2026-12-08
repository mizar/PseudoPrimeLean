/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.PrimeTupleSieveFinite
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Squarefree
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.DivisorReciprocal
import Mathlib.Analysis.Real.Sqrt

/-! # Congruence classes in multidimensional Selberg sieve moments -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The Selberg square for finitely supported coefficients on divisor tuples. -/
@[expose]
public noncomputable def tupleSieveWeight {ι : Type*} (I : Finset ι) (D : Finset (ι → ℕ))
    (L : ι → ℕ → ℕ) (coeff : (ι → ℕ) → ℝ) (t : ℕ) : ℝ :=
  (∑ d ∈ D with ∀ i ∈ I, d i ∣ L i t, coeff d) ^ 2

/-- Taking a square makes the tuple sieve weight nonnegative. -/
public theorem tuple_sieve_weight_nonneg {ι : Type*} (I : Finset ι) (D : Finset (ι → ℕ))
    (L : ι → ℕ → ℕ) (coeff : (ι → ℕ) → ℝ) (t : ℕ) : 0 ≤ tupleSieveWeight I D L coeff t :=
  sq_nonneg _

/-- Each summand of the square is supported where both tuples divide. -/
private theorem tuple_weight_square_expand {ι : Type*} (I : Finset ι) (D : Finset (ι → ℕ))
    (L : ι → ℕ → ℕ) (coeff : (ι → ℕ) → ℝ) (t : ℕ) (v : ℝ) :
    tupleSieveWeight I D L coeff t * v =
      ∑ d ∈ D,
        ∑ e ∈ D,
          if (∀ i ∈ I, d i ∣ L i t) ∧ (∀ i ∈ I, e i ∣ L i t) then coeff d * coeff e * v else 0 := by
  rw [tupleSieveWeight, pow_two, Finset.sum_filter, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hd : ∀ i ∈ I, d i ∣ L i t
  · by_cases he : ∀ i ∈ I, e i ∣ L i t
    · rw [ite_eq_left hd, ite_eq_left he, ite_eq_left (And.intro hd he)]
    · rw [ite_eq_left hd, ite_eq_right he, ite_eq_right (mt And.right he), mul_zero, zero_mul]
  · rw [ite_eq_right hd, ite_eq_right (mt And.left hd), zero_mul, zero_mul]

/-- The moment of a Selberg square against an arbitrary test function.
Expand the square and count the common divisibility conditions on the
original parameter set. The test can be a prime or a small-factor indicator. -/
public theorem tuple_sieve_moment_eq {ι : Type*} (I : Finset ι) (D : Finset (ι → ℕ)) (L : ι → ℕ → ℕ)
    (coeff : (ι → ℕ) → ℝ) (T : Finset ℕ) (f : ℕ → ℝ) :
    (∑ t ∈ T, tupleSieveWeight I D L coeff t * f t) =
      ∑ d ∈ D,
        ∑ e ∈ D,
          coeff d * coeff e *
            ∑ t ∈ T with (∀ i ∈ I, d i ∣ L i t) ∧ (∀ i ∈ I, e i ∣ L i t), f t := by
  simp only [tuple_weight_square_expand]
  rw [Finset.sum_comm (s := T) (t := D)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_comm (s := T) (t := D)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split <;> simp only [mul_zero]

/-- A finite set of divisibility conditions combines to a congruence
at the least common multiple of the corresponding moduli. -/
private theorem tuple_modEq_lcm {ι : Type*} (I : Finset ι) (m : ι → ℕ) (x y : ℕ) :
    (∀ i ∈ I, x ≡ y [MOD m i]) ↔ x ≡ y [MOD I.lcm m] := by
  classical
    induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_implies, implies_true, Finset.lcm_empty, Nat.modEq_one]
  | insert i I hi ih =>
    rw [Finset.lcm_insert, Finset.forall_mem_insert, ih]
    exact Nat.modEq_and_modEq_iff_modEq_lcm

/-- The modulus forced by two tuples and the initial residue condition.
An entry of either tuple may share factors with other entries. The least
common multiple records the common constraint without repeated factors. -/
@[expose]
public def tuplePairModulus {ι : Type*} (I : Finset ι) (W : ℕ) (d e : ι → ℕ) : ℕ :=
  Nat.lcm W (I.lcm fun i ↦ Nat.lcm (d i) (e i))

/-- For compatible tuples with invertible slopes at the divisor moduli,
the constraints describe one residue class. Any solution `r` may be the
representative. This includes the fixed initial class modulo `W`. -/
public theorem tuple_pair_class_iff {ι : Type*} (I : Finset ι) (A B d e : ι → ℕ) {W v r : ℕ}
    (hr : r ≡ v [MOD W]) (hdr : ∀ i ∈ I, d i ∣ A i * r + B i) (her : ∀ i ∈ I, e i ∣ A i * r + B i)
    (hd : ∀ i ∈ I, (d i).Coprime (A i)) (he : ∀ i ∈ I, (e i).Coprime (A i)) (t : ℕ) :
    (t ≡ v [MOD W] ∧ (∀ i ∈ I, d i ∣ A i * t + B i) ∧ (∀ i ∈ I, e i ∣ A i * t + B i)) ↔
      t ≡ r [MOD tuplePairModulus I W d e] := by
  rw [tuplePairModulus, ← Nat.modEq_and_modEq_iff_modEq_lcm, ← tuple_modEq_lcm]
  constructor
  · rintro ⟨ht, hdt, het⟩
    refine ⟨ht.trans hr.symm, fun i hi ↦ Nat.mod_lcm ?_ ?_⟩
    · have h :=
        (Nat.modEq_zero_iff_dvd.mpr (hdt i hi)).trans (Nat.modEq_zero_iff_dvd.mpr (hdr i hi)).symm
      exact Nat.ModEq.cancel_left_of_coprime (hd i hi) (h.add_right_cancel' (B i))
    · have h :=
        (Nat.modEq_zero_iff_dvd.mpr (het i hi)).trans (Nat.modEq_zero_iff_dvd.mpr (her i hi)).symm
      exact Nat.ModEq.cancel_left_of_coprime (he i hi) (h.add_right_cancel' (B i))
  · rintro ⟨ht, h⟩
    refine ⟨ht.trans hr, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have ht' := (h i hi).of_dvd (Nat.dvd_lcm_left (d i) (e i))
      exact
        Nat.modEq_zero_iff_dvd.mp
          (((ht'.mul_left (A i)).add_right (B i)).trans (Nat.modEq_zero_iff_dvd.mpr (hdr i hi)))
    · have ht' := (h i hi).of_dvd (Nat.dvd_lcm_right (d i) (e i))
      exact
        Nat.modEq_zero_iff_dvd.mp
          (((ht'.mul_left (A i)).add_right (B i)).trans (Nat.modEq_zero_iff_dvd.mpr (her i hi)))

/-- Positive divisors give a positive combined modulus. Its size is at most
the initial modulus times the product of the entries of the two tuples. -/
public theorem tuple_pair_modulus_bounds {ι : Type*} (I : Finset ι) (W : ℕ) (d e : ι → ℕ)
    (hW : 0 < W) (hd : ∀ i ∈ I, 0 < d i) (he : ∀ i ∈ I, 0 < e i) :
    0 < tuplePairModulus I W d e ∧
      tuplePairModulus I W d e ≤ W * (∏ i ∈ I, d i) * (∏ i ∈ I, e i) := by
  have hl : (I.lcm fun i ↦ Nat.lcm (d i) (e i)) ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun i hi ↦ Nat.lcm_ne_zero (hd i hi).ne' (he i hi).ne'
  refine ⟨Nat.pos_of_ne_zero (Nat.lcm_ne_zero hW.ne' hl), ?_⟩
  have hp : (I.lcm fun i ↦ Nat.lcm (d i) (e i)) ≤ ∏ i ∈ I, d i * e i := by
    refine
      (Nat.le_of_dvd
            (Finset.prod_pos fun i hi ↦
              Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hd i hi).ne' (he i hi).ne'))
            (Finset.lcm_dvd_prod _ _)).trans
        ?_
    exact Finset.prod_le_prod fun i hi ↦ Nat.lcm_le_mul (hd i hi) (he i hi)
  exact
    (Nat.lcm_le_mul hW (Nat.pos_of_ne_zero hl)).trans
      (by
        rw [Nat.mul_assoc, ← Finset.prod_mul_distrib]
        exact Nat.mul_le_mul_left _ hp)

/-- At a root of a primitive affine form the slope is invertible modulo the prime. -/
public theorem affine_root_coprime_slope {A B r p : ℕ} (hp : p.Prime) (hAB : A.Coprime B)
    (hd : p ∣ A * r + B) : p.Coprime A := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hA
  have hB := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hA r)).mpr hd
  exact hp.not_dvd_one (hAB.gcd_eq_one ▸ Nat.dvd_gcd hA hB)

/-- Select one index from the forms in `I` that vanish at `r` modulo `p`.
Return none if the residue is not a root of any form. The same index is
used for all divisor tuples, even when several forms have that root. -/
@[expose]
public noncomputable def sieveRootIndex {ι : Type*} (I : Finset ι) (L : ι → ℕ → ℕ) (p r : ℕ) :
    Option ι := by classical exact if h : ∃ i ∈ I, p ∣ L i r then some h.choose else none

/-- Every root has a representative in the index set, and the represented
form vanishes there. This provides the prime-by-prime support for the sieve. -/
public theorem sieve_root_index_exists {ι : Type*} {I : Finset ι} {L : ι → ℕ → ℕ} {p r : ℕ}
    (h : ∃ i ∈ I, p ∣ L i r) : ∃ i ∈ I, p ∣ L i r ∧ sieveRootIndex I L p r = some i := by
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by rw [sieveRootIndex, dite_eq_left h]⟩

/-- On the common divisibility locus, each prime of a supported divisor is
assigned to that component by the root selector. For an affine form, reduction
of the parameter modulo the prime preserves the root condition. -/
@[expose]
public def UsesSieveRoots {ι : Type*} (I : Finset ι) (L : ι → ℕ → ℕ) (d : ι → ℕ) : Prop :=
  ∀ i ∈ I, ∀ p : ℕ, p.Prime → p ∣ d i → ∀ r : ℕ, p ∣ L i r → sieveRootIndex I L p r = some i

/-- For any compatible pair, local choices separate distinct components.
The common prime would have to select both indices at the same root. -/
public theorem tuple_lcms_pairwise {ι : Type*} {I : Finset ι} {L : ι → ℕ → ℕ} {d e : ι → ℕ} {r : ℕ}
    (hd : UsesSieveRoots I L d) (he : UsesSieveRoots I L e) (hdr : ∀ i ∈ I, d i ∣ L i r)
    (her : ∀ i ∈ I, e i ∣ L i r) :
    Set.Pairwise (↑I : Set ι) (Nat.Coprime.onFun fun i ↦ Nat.lcm (d i) (e i)) := by
  intro i hi j hj hij
  refine Nat.coprime_of_dvd fun p hp hpi hpj ↦ hij ?_
  have selected {a : ι} (ha : a ∈ I) (hpa : p ∣ Nat.lcm (d a) (e a)) :
    sieveRootIndex I L p r = some a := by
    rcases
      hp.dvd_mul.mp
        (hpa.trans (Nat.lcm_dvd (dvd_mul_right (d a) (e a)) (dvd_mul_left (e a) (d a)))) with
      h | h
    · exact hd a ha p hp h r (h.trans (hdr a ha))
    · exact he a ha p hp h r (h.trans (her a ha))
  exact Option.some.inj ((selected hi hpi).symm.trans (selected hj hpj))

/-- Maynard's local root selection makes the combined modulus multiplicative
on compatible tuples. Coprimality with the initial modulus separates its
factor from the product of componentwise least common multiples. -/
public theorem tuple_pair_modulus_of_roots {ι : Type*} {I : Finset ι} {L : ι → ℕ → ℕ} {d e : ι → ℕ}
    {W r : ℕ} (hd : UsesSieveRoots I L d) (he : UsesSieveRoots I L e) (hdr : ∀ i ∈ I, d i ∣ L i r)
    (her : ∀ i ∈ I, e i ∣ L i r) (hW : ∀ i ∈ I, W.Coprime (Nat.lcm (d i) (e i))) :
    tuplePairModulus I W d e = W * ∏ i ∈ I, Nat.lcm (d i) (e i) := by
  rw [tuplePairModulus, Finset.lcm_eq_prod (tuple_lcms_pairwise hd he hdr her)]
  exact (Nat.coprime_prod_right_iff.mpr hW).lcm_eq_mul

/-- A representative for the intersection of the divisibility conditions
of two divisor tuples with the initial residue class. Return none when
there is no parameter satisfying all the conditions. -/
@[expose]
public noncomputable def tuplePairRoot {ι : Type*} (I : Finset ι) (A B d e : ι → ℕ) (W v : ℕ) :
    Option ℕ := by
  classical
    exact
    if h :
        ∃ t : ℕ,
          t ≡ v [MOD W] ∧ (∀ i ∈ I, d i ∣ A i * t + B i) ∧ (∀ i ∈ I, e i ∣ A i * t + B i) then
      some h.choose
    else none

/-- On the support selected by the roots, the parameter main term for a pair
is either zero or the interval length divided by a product. This is the
per-pair form used to expand the total parameter main term into local factors. -/
public theorem tuple_pair_count_main_prod {ι : Type*} (I : Finset ι) (A B d e : ι → ℕ) (W v Y : ℕ)
    (hd : UsesSieveRoots I (fun i t ↦ A i * t + B i) d)
    (he : UsesSieveRoots I (fun i t ↦ A i * t + B i) e)
    (hW : ∀ i ∈ I, W.Coprime (Nat.lcm (d i) (e i))) :
    (tuplePairRoot I A B d e W v).elim 0 (fun _ ↦ (Y : ℝ) / tuplePairModulus I W d e) =
      (tuplePairRoot I A B d e W v).elim 0
        (fun _ ↦ (Y : ℝ) / (W * ∏ i ∈ I, Nat.lcm (d i) (e i) : ℕ)) := by
  classical
  by_cases h :
    ∃ t : ℕ, t ≡ v [MOD W] ∧ (∀ i ∈ I, d i ∣ A i * t + B i) ∧ (∀ i ∈ I, e i ∣ A i * t + B i)
  · rw [tuple_pair_modulus_of_roots hd he h.choose_spec.2.1 h.choose_spec.2.2 hW]
  · simp only [tuplePairRoot, dite_eq_right h, Option.elim_none]

/-- A prime affine value above the sieve cutoff has no nontrivial supported
divisor in its own coordinate. This eliminates that coordinate in the
prime-hit main term before forming its local factors. -/
public theorem tuple_entry_eq_one_of_prime {ι : Type*} (I : Finset ι) {d : ι → ℕ} {i : ι} {n R : ℕ}
    (hi : i ∈ I) (hpos : ∀ j ∈ I, 0 < d j) (hprod : (∏ j ∈ I, d j) ≤ R) (hn : n.Prime) (hRn : R < n)
    (hd : d i ∣ n) : d i = 1 := by
  have hdi := (Nat.le_of_dvd (Finset.prod_pos hpos) (Finset.dvd_prod_of_mem d hi)).trans hprod
  exact ((Nat.dvd_prime hn).mp hd).resolve_right (hdi.trans_lt hRn).ne

/-- At a prime hit above the cutoff, restrict the Selberg square to the
tuples whose entry at the hit coordinate is one. The square has the same
value, so this restriction may be made before expanding the hit moment. -/
public theorem tuple_sieve_weight_at_prime {ι : Type*} (I : Finset ι) (D : Finset (ι → ℕ))
    (L : ι → ℕ → ℕ) (coeff : (ι → ℕ) → ℝ) {t R : ℕ} {i : ι} (hi : i ∈ I) (hn : (L i t).Prime)
    (hR : R < L i t) (hpos : ∀ d ∈ D, ∀ j ∈ I, 0 < d j) (hprod : ∀ d ∈ D, (∏ j ∈ I, d j) ≤ R) :
    tupleSieveWeight I D L coeff t = tupleSieveWeight I (D.filter fun d ↦ d i = 1) L coeff t := by
  classical
  simp only [tupleSieveWeight]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext d
  simp only [Finset.mem_filter]
  exact
    ⟨fun ⟨hd, h⟩ ↦
      ⟨⟨hd, tuple_entry_eq_one_of_prime I hi (hpos d hd) (hprod d hd) hn hR (h i hi)⟩, h⟩,
      fun ⟨⟨hd, _⟩, h⟩ ↦ ⟨hd, h⟩⟩

/-- Evaluate a moment by the combined residue classes. For any base
parameter set and test function, incompatible systems contribute zero. -/
public theorem tuple_sieve_moment_classes {ι : Type*} (I : Finset ι) (D : Finset (ι → ℕ))
    (A B : ι → ℕ) (coeff : (ι → ℕ) → ℝ) (W v : ℕ) (T : Finset ℕ) (f : ℕ → ℝ)
    (hA : ∀ d ∈ D, ∀ i ∈ I, (d i).Coprime (A i)) :
    (∑ t ∈ T with t ≡ v [MOD W], tupleSieveWeight I D (fun i n ↦ A i * n + B i) coeff t * f t) =
      ∑ d ∈ D,
        ∑ e ∈ D,
          coeff d * coeff e *
            ((tuplePairRoot I A B d e W v).elim 0 fun r ↦
              ∑ t ∈ T with t ≡ r [MOD tuplePairModulus I W d e], f t) := by
  rw [tuple_sieve_moment_eq]
  refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun e he ↦ ?_
  congr 1
  rw [Finset.filter_filter]
  classical
  by_cases hr :
    ∃ t : ℕ, t ≡ v [MOD W] ∧ (∀ i ∈ I, d i ∣ A i * t + B i) ∧ (∀ i ∈ I, e i ∣ A i * t + B i)
  · simp only [tuplePairRoot, dite_eq_left hr, Option.elim_some]
    congr 1
    ext t
    simp only [Finset.mem_filter]
    rw [tuple_pair_class_iff I A B d e hr.choose_spec.1 hr.choose_spec.2.1 hr.choose_spec.2.2
        (hA d hd) (hA e he)]
  · simp only [tuplePairRoot, dite_eq_right hr, Option.elim_none]
    have he' :
      (T.filter fun t ↦
          t ≡ v [MOD W] ∧ (∀ i ∈ I, d i ∣ A i * t + B i) ∧ (∀ i ∈ I, e i ∣ A i * t + B i)) =
        ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ hr ⟨t, (Finset.mem_filter.mp ht).2⟩
    rw [he', Finset.sum_empty]

/-- The parameter count in a compatible pair of tuples differs from
the interval length divided by its modulus by at most one. -/
public theorem tuple_pair_dyadic_error {ι : Type*} (I : Finset ι) (A B d e : ι → ℕ) {W v r Y : ℕ}
    (hr : r ≡ v [MOD W]) (hdr : ∀ i ∈ I, d i ∣ A i * r + B i) (her : ∀ i ∈ I, e i ∣ A i * r + B i)
    (hd : ∀ i ∈ I, (d i).Coprime (A i)) (he : ∀ i ∈ I, (e i).Coprime (A i))
    (hq : 0 < tuplePairModulus I W d e) :
    |(((Finset.Ico Y (2 * Y)).filter
                (fun t ↦
                  t ≡ v [MOD W] ∧
                    (∀ i ∈ I, d i ∣ A i * t + B i) ∧ (∀ i ∈ I, e i ∣ A i * t + B i))).card :
            ℝ) -
          (Y : ℝ) / tuplePairModulus I W d e| ≤
      1 := by
  have hf :
    (Finset.Ico Y (2 * Y)).filter
        (fun t ↦ t ≡ v [MOD W] ∧ (∀ i ∈ I, d i ∣ A i * t + B i) ∧ (∀ i ∈ I, e i ∣ A i * t + B i)) =
      (Finset.Ico Y (2 * Y)).filter (fun t ↦ t ≡ r [MOD tuplePairModulus I W d e]) := by
    ext t
    simp only [Finset.mem_filter, tuple_pair_class_iff I A B d e hr hdr her hd he]
  rw [hf]
  exact dyadic_residue_error Y _ r hq

/-- Group the absolute errors of the expanded moment by their modulus.
For each modulus, only its total absolute coefficient mass multiplies
the supremum of the corresponding residue-class error. -/
public theorem grouped_sieve_error_le {ι : Type*} (S : Finset ι) (Q : Finset ℕ) (q : ι → ℕ)
    (coeff actual main : ι → ℝ) (err : ℕ → ℝ) (hQ : ∀ i ∈ S, q i ∈ Q)
    (he : ∀ i ∈ S, |actual i - main i| ≤ err (q i)) :
    |(∑ i ∈ S, coeff i * actual i) - ∑ i ∈ S, coeff i * main i| ≤
      ∑ m ∈ Q, (∑ i ∈ S with q i = m, |coeff i|) * err m := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ S, |coeff i| * err (q i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (he i hi) (abs_nonneg _)
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to hQ]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

/-- A compatible residue class in which the proposed prime value is
not coprime to the modulus contains no prime values above that modulus.
Hence only reduced classes contribute to an affine prime moment. -/
public theorem affine_prime_class_empty {A B q r : ℕ} (T : Finset ℕ) (hq : 0 < q)
    (hbig : ∀ t ∈ T, q < A * t + B) (hr : ¬(A * r + B).Coprime q) :
    (T.filter fun t ↦ t ≡ r [MOD q] ∧ (A * t + B).Prime) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, hm, hp⟩ := Finset.mem_filter.mp ht
  have hn : (A * t + B).Coprime q :=
    hp.coprime_iff_not_dvd.mpr (fun hd ↦ (Nat.not_le_of_gt (hbig t ht)) (Nat.le_of_dvd hq hd))
  apply hr
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm (A * r + B) q, Nat.gcd_rec q, ←
    show (A * t + B) % q = (A * r + B) % q from (hm.mul_left A).add_right B, ← Nat.gcd_rec,
    Nat.gcd_comm q]
  exact hn

/-- The main term for prime values in one index class. Reduced classes receive the
observed prime count scaled by the totient ratio, and other classes receive zero. -/
@[expose]
public noncomputable def affinePrimeMain (A B : ℕ) (T : Finset ℕ) (q r : ℕ) : ℝ :=
  if (A * r + B).Coprime q then ((A.totient : ℝ) / ((A * q).totient : ℝ)) * T.card else 0

/-- The maximum absolute discrepancy for reduced classes of one affine prime-value count. -/
@[expose]
public noncomputable def affinePrimeError (A B : ℕ) (T : Finset ℕ) (q : ℕ) : ℝ :=
  residueErrorMax q (fun r ↦ (A * r + B).Coprime q)
    (fun r ↦
      |((T.filter (fun t ↦ t % q = r % q)).card : ℝ) -
          ((A.totient : ℝ) / ((A * q).totient : ℝ)) * T.card|)

/-- Passing to the least residue representative preserves an affine value's coprimality. -/
private theorem affine_coprime_mod {A B q r : ℕ} (h : (A * r + B).Coprime q) :
    (A * (r % q) + B).Coprime q := by
  have he : (A * (r % q) + B) % q = (A * r + B) % q := ((Nat.mod_modEq r q).mul_left A).add_right B
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm _ q, Nat.gcd_rec q, he, ← Nat.gcd_rec, Nat.gcd_comm]
  exact Nat.coprime_iff_gcd_eq_one.mp h

/-- The maximal reduced-class error bounds the discrepancy at any representative.
A nonreduced class has no prime values when each prime value exceeds the modulus. -/
private theorem affine_prime_class_error_le {A B Y q r : ℕ} {T : Finset ℕ} (hA : 0 < A)
    (hT : T ⊆ Finset.Ico Y (2 * Y)) (hq : 0 < q) (hqY : q ≤ Y) (hp : ∀ t ∈ T, (A * t + B).Prime)
    (hbig : ∀ t ∈ T, q < A * t + B) :
    |(∑ _t ∈ T with _t ≡ r [MOD q], (1 : ℝ)) - affinePrimeMain A B T q r| ≤
      affinePrimeError A B T q := by
  classical
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hr : (A * r + B).Coprime q
  · rw [affinePrimeMain, ite_eq_left hr]
    exact
      residue_error_le_max (r := r) hq (fun u ↦ (A * u + B).Coprime q)
        (fun u ↦
          |((T.filter (fun t ↦ t % q = u % q)).card : ℝ) -
              ((A.totient : ℝ) / ((A * q).totient : ℝ)) * T.card|)
        (affine_coprime_mod hr) (by simp only [Nat.mod_mod])
  · have he : (T.filter fun t ↦ t ≡ r [MOD q]) = ∅ := by
      rw [← affine_prime_class_empty T hq hbig hr]
      exact Finset.filter_congr fun t ht ↦ ⟨fun h ↦ ⟨h, hp t ht⟩, And.left⟩
    rw [he, affinePrimeMain, ite_eq_right hr, Finset.card_empty, Nat.cast_zero, sub_zero, abs_zero]
    exact (dyadic_affine_error_max_bounds (A := A) (fun u ↦ (A * u + B).Coprime q) hA hT hq hqY).1

/-- Each combined modulus in the expanded moment is at most `W * R^2`
when both divisor tuples have product at most `R`. This is the cutoff
to compare with the available progression distribution. -/
public theorem tuple_pair_modulus_le {ι : Type*} (I : Finset ι) (d e : ι → ℕ) {W R : ℕ} (hW : 0 < W)
    (hd : ∀ i ∈ I, 0 < d i) (he : ∀ i ∈ I, 0 < e i) (hdR : (∏ i ∈ I, d i) ≤ R)
    (heR : (∏ i ∈ I, e i) ≤ R) : tuplePairModulus I W d e ≤ W * R ^ 2 := by
  rw [pow_two, ← Nat.mul_assoc]
  exact
    (tuple_pair_modulus_bounds I W d e hW hd he).2.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left W hdR) heR)

/-- Replace the class sums in a Selberg moment by proposed main terms.
The error is a sum over the combined modulus, with the absolute
products of tuple coefficients as multiplicities. The test function
may count parameters, prime values, or a selected small-factor event. -/
public theorem tuple_sieve_moment_error {ι : Type*} (I : Finset ι) (D : Finset (ι → ℕ))
    (A B : ι → ℕ) (coeff : (ι → ℕ) → ℝ) (W v : ℕ) (T : Finset ℕ) (f : ℕ → ℝ) (Q : Finset ℕ)
    (main : ℕ → ℕ → ℝ) (err : ℕ → ℝ) (hA : ∀ d ∈ D, ∀ i ∈ I, (d i).Coprime (A i))
    (hQ : ∀ d ∈ D, ∀ e ∈ D, tuplePairModulus I W d e ∈ Q) (herr : ∀ q ∈ Q, 0 ≤ err q)
    (hE :
      ∀ d ∈ D,
        ∀ e ∈ D,
          ∀ r,
            tuplePairRoot I A B d e W v = some r →
              let q := tuplePairModulus I W d e
              |(∑ t ∈ T with t ≡ r [MOD q], f t) - main q r| ≤ err q) :
    |(∑ t ∈ T with t ≡ v [MOD W], tupleSieveWeight I D (fun i n ↦ A i * n + B i) coeff t * f t) -
          ∑ d ∈ D,
            ∑ e ∈ D,
              coeff d * coeff e *
                ((tuplePairRoot I A B d e W v).elim 0 (main (tuplePairModulus I W d e)))| ≤
      ∑ q ∈ Q,
        (∑ x ∈ D ×ˢ D with tuplePairModulus I W x.1 x.2 = q, |coeff x.1 * coeff x.2|) * err q := by
  rw [tuple_sieve_moment_classes I D A B coeff W v T f hA]
  classical
  let q (x : (ι → ℕ) × (ι → ℕ)) := tuplePairModulus I W x.1 x.2
  let root (x : (ι → ℕ) × (ι → ℕ)) := tuplePairRoot I A B x.1 x.2 W v
  let weight (x : (ι → ℕ) × (ι → ℕ)) := coeff x.1 * coeff x.2
  let value (x : (ι → ℕ) × (ι → ℕ)) := (root x).elim 0 fun r ↦ ∑ t ∈ T with t ≡ r [MOD q x], f t
  let expected (x : (ι → ℕ) × (ι → ℕ)) := (root x).elim 0 (main (q x))
  have hq (x : (ι → ℕ) × (ι → ℕ)) (hx : x ∈ D ×ˢ D) : q x ∈ Q :=
    hQ _ (Finset.mem_product.mp hx).1 _ (Finset.mem_product.mp hx).2
  have happ (x : (ι → ℕ) × (ι → ℕ)) (hx : x ∈ D ×ˢ D) : |value x - expected x| ≤ err (q x) := by
    cases he : root x with
    | none =>
      simpa only [value, expected, he, Option.elim_none, sub_self, abs_zero] using herr _ (hq x hx)
    | some r =>
      simpa only [value, expected, he, Option.elim_some] using
        hE _ (Finset.mem_product.mp hx).1 _ (Finset.mem_product.mp hx).2 r he
  have hh := grouped_sieve_error_le (D ×ˢ D) Q q weight value expected err hq happ
  simpa only [Finset.sum_product, q, root, weight, value, expected] using hh

/-- A positive integer whose prime divisors are at least `z > 1`
and whose value is at most `z^b` has at most `b` distinct prime divisors. -/
private theorem rough_prime_factors_card {n b : ℕ} {z : ℝ} (hn : 0 < n) (hz : 1 < z)
    (hval : (n : ℝ) ≤ z ^ b) (hrough : ∀ p ∈ n.primeFactors, z ≤ (p : ℝ)) :
    n.primeFactors.card ≤ b := by
  have hlo : z ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, (p : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans hz.le) hrough
  have hup : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ n := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  exact (pow_le_pow_iff_right₀ hz).mp (hlo.trans (hup.trans hval))

/-- Count the squarefree divisors of a positive integer by its prime subsets. -/
private theorem squarefree_divisors_card {n : ℕ} (hn : 0 < n) :
    (n.divisors.filter Squarefree).card = 2 ^ n.primeFactors.card := by
  rw [Finset.card_def, Nat.divisors_filter_squarefree hn.ne', Multiset.card_map, ← Finset.card_def,
    Finset.card_powerset, Nat.factors_eq]
  rfl

/-- Each tuple entry divides the combined modulus. -/
private theorem tuple_pair_divides {ι : Type*} (I : Finset ι) (W : ℕ) (d e : ι → ℕ) {i : ι}
    (hi : i ∈ I) : d i ∣ tuplePairModulus I W d e ∧ e i ∣ tuplePairModulus I W d e := by
  have h : Nat.lcm (d i) (e i) ∣ tuplePairModulus I W d e :=
    (Finset.dvd_lcm hi).trans (Nat.dvd_lcm_right _ _)
  exact ⟨(Nat.dvd_lcm_left _ _).trans h, (Nat.dvd_lcm_right _ _).trans h⟩

/-- Bound the absolute coefficient products at a positive combined modulus `q`.
Every entry in either squarefree tuple is a squarefree divisor of `q`. Counting
the two tuples in the product of their divisor sets bounds the grouped error. -/
public theorem tuple_pair_fiber_weight_le {ι : Type*} [Fintype ι] (D : Finset (ι → ℕ))
    (coeff : (ι → ℕ) → ℝ) (W : ℕ) {q : ℕ} {C : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (hc : ∀ d ∈ D, |coeff d| ≤ C) (hD : ∀ d ∈ D, ∀ i, Squarefree (d i)) :
    (∑ x ∈ D ×ˢ D with tuplePairModulus Finset.univ W x.1 x.2 = q, |coeff x.1 * coeff x.2|) ≤
      ((2 : ℝ) ^ (q.primeFactors.card * Fintype.card ι) * C) ^ 2 := by
  classical
  let F := (D ×ˢ D).filter fun x ↦ tuplePairModulus Finset.univ W x.1 x.2 = q
  let P := Fintype.piFinset fun _ : ι ↦ q.divisors.filter Squarefree
  have hsub : F ⊆ P ×ˢ P := by
    intro x hx
    obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hx
    obtain ⟨hd, he⟩ := Finset.mem_product.mp hmem
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_, Fintype.mem_piFinset.mpr ?_⟩
    · intro i
      have h := (tuple_pair_divides Finset.univ W x.1 x.2 (Finset.mem_univ i)).1
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨heq ▸ h, hq.ne'⟩, hD _ hd i⟩
    · intro i
      have h := (tuple_pair_divides Finset.univ W x.1 x.2 (Finset.mem_univ i)).2
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨heq ▸ h, hq.ne'⟩, hD _ he i⟩
  have hp : P.card = 2 ^ (q.primeFactors.card * Fintype.card ι) := by
    rw [Fintype.card_piFinset, squarefree_divisors_card hq, Finset.prod_const, Finset.card_univ,
      pow_mul]
  have hcard : F.card ≤ (2 ^ (q.primeFactors.card * Fintype.card ι)) ^ 2 := by
    exact (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_product, hp, pow_two])
  calc
    _ ≤ ∑ _x ∈ F, C ^ 2 := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hd, he⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
      rw [abs_mul, pow_two]
      exact mul_le_mul (hc _ hd) (hc _ he) (abs_nonneg _) hC
    _ = (F.card : ℝ) * C ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

/-- Replace the reciprocal totient by a reciprocal modulus and a factor of two per prime. -/
private theorem totient_weight_le {q : ℕ} {K : ℝ} (hq : 0 < q) (hK : 0 ≤ K) :
    K / (q.totient : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card * (K / (q : ℝ)) := by
  let b := ∏ p ∈ q.primeFactors, ((p : ℝ) - 1)
  have hpos : 0 < b := by
    apply Finset.prod_pos
    intro p hp
    exact sub_pos.mpr (Nat.one_lt_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_lt)
  have hprod : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (2 : ℝ) ^ q.primeFactors.card * b := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
    intro p hp
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith only [hp₂]
  have hf : (q.totient : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) = q * b := by
    have he := congrArg (fun n : ℕ ↦ (n : ℝ)) (Nat.totient_mul_prod_primeFactors q)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod] at he
    convert he using 2
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  have hqφ : (q : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card * q.totient := by
    apply le_of_mul_le_mul_right _ hpos
    rw [← hf, mul_comm ((2 : ℝ) ^ q.primeFactors.card), mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)) (Nat.cast_pos.mpr hq)).mpr
  exact (mul_le_mul_of_nonneg_left hqφ hK).trans_eq (by ring)

/-- Bound the error of a tuple moment with uniformly bounded squarefree coefficients.
For the class errors, `E` bounds the unweighted sum and `K / q.totient` bounds
one term. Cauchy–Schwarz separates the distribution estimate from a reciprocal
modulus sum weighted by the number of distinct prime factors. -/
public theorem tuple_sieve_squarefree_error {ι : Type*} [Fintype ι] (D : Finset (ι → ℕ))
    (A B : ι → ℕ) (coeff : (ι → ℕ) → ℝ) (W v : ℕ) (T Q : Finset ℕ) (f : ℕ → ℝ) (main : ℕ → ℕ → ℝ)
    (err : ℕ → ℝ) {C K E : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hc : ∀ d ∈ D, |coeff d| ≤ C)
    (hD : ∀ d ∈ D, ∀ i, Squarefree (d i)) (hA : ∀ d ∈ D, ∀ i, (d i).Coprime (A i))
    (hQ : ∀ d ∈ D, ∀ e ∈ D, tuplePairModulus Finset.univ W d e ∈ Q) (hpos : ∀ q ∈ Q, 0 < q)
    (herr : ∀ q ∈ Q, 0 ≤ err q ∧ err q ≤ K / (q.totient : ℝ)) (havg : ∑ q ∈ Q, err q ≤ E)
    (hE :
      ∀ d ∈ D,
        ∀ e ∈ D,
          ∀ r,
            tuplePairRoot Finset.univ A B d e W v = some r →
              let q := tuplePairModulus Finset.univ W d e
              |(∑ t ∈ T with t ≡ r [MOD q], f t) - main q r| ≤ err q) :
    |(∑ t ∈ T with t ≡ v [MOD W],
            tupleSieveWeight Finset.univ D (fun i n ↦ A i * n + B i) coeff t * f t) -
          ∑ d ∈ D,
            ∑ e ∈ D,
              coeff d * coeff e *
                ((tuplePairRoot Finset.univ A B d e W v).elim 0
                  (main (tuplePairModulus Finset.univ W d e)))| ≤
      C ^ 2 *
        (Real.sqrt
            (∑ q ∈ Q,
              ((2 : ℝ) ^ (q.primeFactors.card * Fintype.card ι)) ^ 4 *
                ((2 : ℝ) ^ q.primeFactors.card * (K / (q : ℝ)))) *
          Real.sqrt E) := by
  let a (q : ℕ) := (2 : ℝ) ^ (q.primeFactors.card * Fintype.card ι)
  let u (q : ℕ) := a q ^ 2 * Real.sqrt (err q)
  have hf : ∀ q ∈ Q, u q ^ 2 = a q ^ 4 * err q := by
    intro q hq
    simp only [u, mul_pow, ← pow_mul, Nat.reduceMul, Real.sq_sqrt (herr q hq).1]
  have hg : ∀ q ∈ Q, u q * Real.sqrt (err q) = a q ^ 2 * err q := by
    intro q hq
    dsimp only [u]
    rw [mul_assoc, ← pow_two, Real.sq_sqrt (herr q hq).1]
  refine
    (tuple_sieve_moment_error Finset.univ D A B coeff W v T f Q main err (fun d hd i _ ↦ hA d hd i)
          hQ (fun q hq ↦ (herr q hq).1) hE).trans
      ?_
  calc
    _ ≤ ∑ q ∈ Q, C ^ 2 * (u q * Real.sqrt (err q)) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [hg q hq, ← mul_assoc, mul_comm (C ^ 2), ← mul_pow]
      exact
        mul_le_mul_of_nonneg_right (tuple_pair_fiber_weight_le D coeff W (hpos q hq) hC hc hD)
          (herr q hq).1
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have h := Real.sum_mul_le_sqrt_mul_sqrt Q u (fun q ↦ Real.sqrt (err q))
      apply h.trans
      refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro q hq
        rw [hf q hq]
        exact
          mul_le_mul_of_nonneg_left ((herr q hq).2.trans (totient_weight_le (hpos q hq) hK))
            (pow_nonneg (pow_nonneg (by norm_num only) _) _)
      · apply Real.sqrt_le_sqrt
        calc
          _ = ∑ q ∈ Q, err q := Finset.sum_congr rfl fun q hq ↦ Real.sq_sqrt (herr q hq).1
          _ ≤ E := havg

/-- Sum the reciprocal modulus weights through the largest admissible modulus. -/
private theorem tuple_reciprocal_budget_le (k : ℕ) {N : ℕ} {Q : Finset ℕ} {K : ℝ} (hN : 1 ≤ N)
    (hQ : Q ⊆ Finset.Icc 1 N) (hK : 0 ≤ K) :
    (∑ q ∈ Q,
        ((2 : ℝ) ^ (q.primeFactors.card * k)) ^ 4 *
          ((2 : ℝ) ^ q.primeFactors.card * (K / (q : ℝ)))) ≤
      K * (1 + Real.log N) ^ (2 ^ (4 * k + 1) : ℕ) := by
  calc
    _ = K * ∑ q ∈ Q, (((2 ^ (4 * k + 1) : ℕ) : ℝ) ^ q.primeFactors.card) / q := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      let w := q.primeFactors.card
      change
        ((2 : ℝ) ^ (w * k)) ^ 4 * ((2 : ℝ) ^ w * (K / q)) =
          K * (((2 ^ (4 * k + 1) : ℕ) : ℝ) ^ w / q)
      rw [← mul_assoc, ← pow_mul, ← pow_add, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      have he : w * k * 4 + w = (4 * k + 1) * w := by ring
      rw [he]
      ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (Arithmetic.prime_factor_weight_recip_sum_le hN hQ (2 ^ (4 * k + 1))) hK

/-- The squarefree tuple moment has an explicit logarithmic error bound if the
combined moduli are at most `N`. The average error enters as `sqrt E`; the
pointwise error bound and the number of forms determine the other factor. -/
public theorem tuple_sieve_log_error {ι : Type*} [Fintype ι] (D : Finset (ι → ℕ)) (A B : ι → ℕ)
    (coeff : (ι → ℕ) → ℝ) (W v : ℕ) (T Q : Finset ℕ) (f : ℕ → ℝ) (main : ℕ → ℕ → ℝ) (err : ℕ → ℝ)
    {N : ℕ} {C K E : ℝ} (hN : 1 ≤ N) (hcut : Q ⊆ Finset.Icc 1 N) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ d ∈ D, |coeff d| ≤ C) (hD : ∀ d ∈ D, ∀ i, Squarefree (d i))
    (hA : ∀ d ∈ D, ∀ i, (d i).Coprime (A i))
    (hQ : ∀ d ∈ D, ∀ e ∈ D, tuplePairModulus Finset.univ W d e ∈ Q)
    (herr : ∀ q ∈ Q, 0 ≤ err q ∧ err q ≤ K / (q.totient : ℝ)) (havg : ∑ q ∈ Q, err q ≤ E)
    (hE :
      ∀ d ∈ D,
        ∀ e ∈ D,
          ∀ r,
            tuplePairRoot Finset.univ A B d e W v = some r →
              let q := tuplePairModulus Finset.univ W d e
              |(∑ t ∈ T with t ≡ r [MOD q], f t) - main q r| ≤ err q) :
    |(∑ t ∈ T with t ≡ v [MOD W],
            tupleSieveWeight Finset.univ D (fun i n ↦ A i * n + B i) coeff t * f t) -
          ∑ d ∈ D,
            ∑ e ∈ D,
              coeff d * coeff e *
                ((tuplePairRoot Finset.univ A B d e W v).elim 0
                  (main (tuplePairModulus Finset.univ W d e)))| ≤
      C ^ 2 * Real.sqrt (K * (1 + Real.log N) ^ (2 ^ (4 * Fintype.card ι + 1) : ℕ)) *
        Real.sqrt E := by
  refine
    (tuple_sieve_squarefree_error D A B coeff W v T Q f main err hC hK hc hD hA hQ
          (fun q hq ↦ (Finset.mem_Icc.mp (hcut hq)).1) herr havg hE).trans
      ?_
  have hb := Real.sqrt_le_sqrt (tuple_reciprocal_budget_le (Fintype.card ι) hN hcut hK)
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg C)) (Real.sqrt_nonneg E)

/-- Convert the two square-root factors to a prescribed logarithmic saving.
The bound on the coefficient and the logarithmic cost determine the required
exponent in the unweighted distribution estimate. -/
private theorem sieve_log_factor_le {Y : ℝ} {N d a m : ℕ} {C : ℝ} (hN : 1 ≤ N) (hNY : (N : ℝ) ≤ Y)
    (hY : 0 < Y) (hlog : 2 ≤ Real.log Y) (hC : 0 ≤ C) (hc : C ≤ Real.log Y ^ a) :
    C ^ 2 * Real.sqrt (2 * Y * (1 + Real.log N) ^ d) *
        Real.sqrt (Y / Real.log Y ^ (2 * (2 * a + d + m + 1))) ≤
      Y / Real.log Y ^ m := by
  let L := Real.log Y
  have hL : 0 < L := (by norm_num only : (0 : ℝ) < 2).trans_le hlog
  have hLsq : (2 : ℝ) ≤ L ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2) hlog 2
    exact (by norm_num only : (2 : ℝ) ≤ (2 : ℝ) ^ 2).trans h
  have hcut : 1 + Real.log N ≤ L ^ 2 := by
    have hlogN := Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hN)) hNY
    have hm := mul_le_mul_of_nonneg_right (show 2 ≤ L from hlog) hL.le
    rw [← pow_two] at hm
    linarith only [hlogN, hm, hlog]
  have hpow :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN))) hcut d
  have hroot : Real.sqrt (2 * Y * (1 + Real.log N) ^ d) ≤ Real.sqrt Y * L ^ (d + 1) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hL.le _), ?_⟩
    rw [mul_pow, Real.sq_sqrt hY.le, pow_succ L d, mul_pow, ← pow_mul L d 2, Nat.mul_comm d 2,
      pow_mul L 2 d]
    calc
      _ ≤ 2 * Y * (L ^ 2) ^ d := mul_le_mul_of_nonneg_left hpow (mul_nonneg zero_le_two hY.le)
      _ = Y * ((L ^ 2) ^ d * 2) := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hLsq (pow_nonneg (pow_nonneg hL.le _) _)) hY.le
  have hE :
    Real.sqrt (Y / L ^ (2 * (2 * a + d + m + 1))) = Real.sqrt Y / L ^ (2 * a + d + m + 1) := by
    rw [Real.sqrt_div hY.le, mul_comm 2, pow_mul, Real.sqrt_sq (pow_nonneg hL.le _)]
  have hC₂ := pow_le_pow_left₀ hC hc 2
  rw [← show L = Real.log Y from rfl, hE]
  calc
    _ ≤ (L ^ a) ^ 2 * (Real.sqrt Y * L ^ (d + 1)) * (Real.sqrt Y / L ^ (2 * a + d + m + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hC₂ hroot (Real.sqrt_nonneg _) (sq_nonneg _))
        (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hL.le _))
    _ = Y * L ^ (2 * a + (d + 1)) / L ^ (2 * a + d + m + 1) := by
      rw [← mul_div_assoc, ← pow_mul, mul_comm a 2, pow_add L (2 * a) (d + 1)]
      congr 1
      have hs : Real.sqrt Y * Real.sqrt Y = Y := by rw [← pow_two, Real.sq_sqrt hY.le]
      calc
        _ = (Real.sqrt Y * Real.sqrt Y) * (L ^ (2 * a) * L ^ (d + 1)) := by ring
        _ = _ := by rw [hs]
    _ = Y / L ^ m := by
      have he : 2 * a + d + m + 1 = (2 * a + (d + 1)) + m := by ring
      rw [he, pow_add L (2 * a + (d + 1)) m, mul_comm Y,
        mul_div_mul_left _ _ (pow_ne_zero _ hL.ne')]

/-- A squarefree tuple moment on moduli up to `N ≤ Y` has error at most
`Y / (log Y)^m` if its coefficients have size at most `(log Y)^a`.
For the chosen saving, the pointwise class error uses the dyadic bound
`2 * Y / q.totient` and the unweighted sum uses the indicated larger exponent. -/
public theorem tuple_sieve_error_le_log_pow {ι : Type*} [Fintype ι] (D : Finset (ι → ℕ))
    (A B : ι → ℕ) (coeff : (ι → ℕ) → ℝ) (W v : ℕ) (T Q : Finset ℕ) (f : ℕ → ℝ) (main : ℕ → ℕ → ℝ)
    (err : ℕ → ℝ) {N : ℕ} {Y C : ℝ} (a m : ℕ) (hN : 1 ≤ N) (hNY : (N : ℝ) ≤ Y)
    (hlog : 2 ≤ Real.log Y) (hcut : Q ⊆ Finset.Icc 1 N) (hC : 0 ≤ C) (hCa : C ≤ Real.log Y ^ a)
    (hc : ∀ d ∈ D, |coeff d| ≤ C) (hD : ∀ d ∈ D, ∀ i, Squarefree (d i))
    (hA : ∀ d ∈ D, ∀ i, (d i).Coprime (A i))
    (hQ : ∀ d ∈ D, ∀ e ∈ D, tuplePairModulus Finset.univ W d e ∈ Q)
    (herr : ∀ q ∈ Q, 0 ≤ err q ∧ err q ≤ 2 * Y / (q.totient : ℝ))
    (havg : ∑ q ∈ Q, err q ≤ Y / Real.log Y ^ (2 * (2 * a + 2 ^ (4 * Fintype.card ι + 1) + m + 1)))
    (hE :
      ∀ d ∈ D,
        ∀ e ∈ D,
          ∀ r,
            tuplePairRoot Finset.univ A B d e W v = some r →
              let q := tuplePairModulus Finset.univ W d e
              |(∑ t ∈ T with t ≡ r [MOD q], f t) - main q r| ≤ err q) :
    |(∑ t ∈ T with t ≡ v [MOD W],
            tupleSieveWeight Finset.univ D (fun i n ↦ A i * n + B i) coeff t * f t) -
          ∑ d ∈ D,
            ∑ e ∈ D,
              coeff d * coeff e *
                ((tuplePairRoot Finset.univ A B d e W v).elim 0
                  (main (tuplePairModulus Finset.univ W d e)))| ≤
      Y / Real.log Y ^ m := by
  have hY : 0 < Y := (Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hN)).trans_le hNY
  refine
    (tuple_sieve_log_error D A B coeff W v T Q f main err hN hcut hC (mul_nonneg zero_le_two hY.le)
          hc hD hA hQ herr havg hE).trans
      ?_
  exact sieve_log_factor_le hN hNY hY hlog hC hCa

/-- Compute the prime-value moment of a squarefree tuple sieve to within a
prescribed logarithmic error. The input distribution controls the reduced
classes, and the other classes have zero contribution. -/
public theorem tuple_sieve_prime_error {ι : Type*} [Fintype ι] (D : Finset (ι → ℕ)) (A B : ι → ℕ)
    (coeff : (ι → ℕ) → ℝ) (W v A₀ B₀ : ℕ) (T Q : Finset ℕ) {Y : ℕ} {C : ℝ} (a m : ℕ) (hY : 1 ≤ Y)
    (hlog : 2 ≤ Real.log Y) (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hT : T ⊆ Finset.Ico Y (2 * Y))
    (hprime : ∀ t ∈ T, (A₀ * t + B₀).Prime) (hcut : Q ⊆ Finset.Icc 1 Y) (hC : 0 ≤ C)
    (hCa : C ≤ Real.log Y ^ a) (hc : ∀ d ∈ D, |coeff d| ≤ C) (hD : ∀ d ∈ D, ∀ i, Squarefree (d i))
    (hA : ∀ d ∈ D, ∀ i, (d i).Coprime (A i))
    (hQ : ∀ d ∈ D, ∀ e ∈ D, tuplePairModulus Finset.univ W d e ∈ Q)
    (havg :
      ∑ q ∈ Q, affinePrimeError A₀ B₀ T q ≤
        (Y : ℝ) / Real.log Y ^ (2 * (2 * a + 2 ^ (4 * Fintype.card ι + 1) + m + 1))) :
    |(∑ t ∈ T with t ≡ v [MOD W],
            tupleSieveWeight Finset.univ D (fun i n ↦ A i * n + B i) coeff t) -
          ∑ d ∈ D,
            ∑ e ∈ D,
              coeff d * coeff e *
                ((tuplePairRoot Finset.univ A B d e W v).elim 0
                  (affinePrimeMain A₀ B₀ T (tuplePairModulus Finset.univ W d e)))| ≤
      (Y : ℝ) / Real.log Y ^ m := by
  have hdis (q : ℕ) (hq : q ∈ Q) :
    0 ≤ affinePrimeError A₀ B₀ T q ∧ affinePrimeError A₀ B₀ T q ≤ 2 * (Y : ℝ) / q.totient :=
    dyadic_affine_error_max_bounds (fun r ↦ (A₀ * r + B₀).Coprime q) hA₀ hT
      (Finset.mem_Icc.mp (hcut hq)).1 (Finset.mem_Icc.mp (hcut hq)).2
  simpa only [mul_one] using
    tuple_sieve_error_le_log_pow D A B coeff W v T Q (fun _ ↦ 1) (affinePrimeMain A₀ B₀ T)
      (affinePrimeError A₀ B₀ T) a m hY le_rfl hlog hcut hC hCa hc hD hA hQ hdis havg
      (fun d hd e he r _ ↦ by
        have hq := Finset.mem_Icc.mp (hcut (hQ d hd e he))
        apply affine_prime_class_error_le hA₀ hT hq.1 hq.2 hprime
        intro t ht
        have htY := (Finset.mem_Ico.mp (hT ht)).1
        have hOne : 1 ≤ A₀ := hA₀
        have hm : t ≤ A₀ * t := by simpa only [one_mul] using Nat.mul_le_mul_right t hOne
        exact (hq.2.trans (htY.trans hm)).trans_lt (Nat.lt_add_of_pos_right hB₀))

/-- For every fixed coefficient exponent and requested logarithmic saving,
the total dyadic parameter moment eventually agrees with its compatible-class
main terms up to that error. The main term of one class is `Y/q`. -/
public theorem dyadic_tuple_parameter_moment {ι : Type*} [Fintype ι] (a m : ℕ) :
    ∀ᶠ Y : ℕ in Filter.atTop,
      ∀ (D : Finset (ι → ℕ)) (A B : ι → ℕ) (coeff : (ι → ℕ) → ℝ) (W v : ℕ) (Q : Finset ℕ) {C : ℝ},
        0 ≤ C →
          C ≤ Real.log Y ^ a →
          (∀ d ∈ D, |coeff d| ≤ C) →
          (∀ d ∈ D, ∀ i, Squarefree (d i)) →
          (∀ d ∈ D, ∀ i, (d i).Coprime (A i)) →
          (∀ q ∈ Q, 0 < q ∧ (q : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ)) →
          (∀ d ∈ D, ∀ e ∈ D, tuplePairModulus Finset.univ W d e ∈ Q) →
          |(∑ t ∈ Finset.Ico Y (2 * Y) with t ≡ v [MOD W],
                  tupleSieveWeight Finset.univ D (fun i n ↦ A i * n + B i) coeff t) -
                ∑ d ∈ D,
                  ∑ e ∈ D,
                    coeff d * coeff e *
                      ((tuplePairRoot Finset.univ A B d e W v).elim 0
                        (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))| ≤
            (Y : ℝ) / Real.log Y ^ m := by
  let n := 2 * (2 * a + 2 ^ (4 * Fintype.card ι + 1) + m + 1)
  have hl :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (2 : ℝ)
  filter_upwards [dyadic_parameter_max_dist n, hl, Filter.eventually_ge_atTop (1 : ℕ)] with Y hdist
    hlog hY D A B coeff W v Q C hC hCa hcoeff hsq hA hmods hQ
  have hcut : Q ⊆ Finset.Icc 1 Y := by
    intro q hq
    exact
      Finset.mem_Icc.mpr
        ⟨(hmods q hq).1,
          Nat.cast_le.mp
            ((hmods q hq).2.trans
              (Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hY) (by norm_num only)))⟩
  have hb (q : ℕ) (hq : q ∈ Q) :
    0 ≤ dyadicParameterError Y q ∧ dyadicParameterError Y q ≤ 2 * (Y : ℝ) / q.totient :=
    dyadic_parameter_error_bounds (hmods q hq).1 (Finset.mem_Icc.mp (hcut hq)).2
  simpa only [mul_one] using
    tuple_sieve_error_le_log_pow D A B coeff W v (Finset.Ico Y (2 * Y)) Q (fun _ ↦ 1)
      (fun q _ ↦ (Y : ℝ) / q) (dyadicParameterError Y) a m hY le_rfl hlog hcut hC hCa hcoeff hsq hA
      hQ hb (hdist Q hmods).1
      (fun d hd e he r _ ↦ by
        let q := tuplePairModulus Finset.univ W d e
        have hq := (hmods q (hQ d hd e he)).1
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact
          residue_error_le_max (r := r) hq (fun _ ↦ True)
            (fun u ↦
              |(((Finset.Ico Y (2 * Y)).filter (fun t ↦ t % q = u % q)).card : ℝ) - (Y : ℝ) / q|)
            trivial (by simp only [Nat.mod_mod]))

/-- A bound on the squarefree tuple coefficients and the number of prime
divisors per affine value gives a pointwise upper bound for the weight.
If each value is at most `z^b` and has no prime divisor below `z`,
at most `2^(b*k)` tuples contribute, with `k` the number of forms. -/
public theorem rough_tuple_weight_le {ι : Type*} [Fintype ι] (D : Finset (ι → ℕ)) (L : ι → ℕ → ℕ)
    (coeff : (ι → ℕ) → ℝ) {t b : ℕ} {z C : ℝ} (hz : 1 < z) (hC : 0 ≤ C)
    (hc : ∀ d ∈ D, |coeff d| ≤ C) (hD : ∀ d ∈ D, ∀ i, Squarefree (d i))
    (hL : ∀ i, 0 < L i t ∧ (L i t : ℝ) ≤ z ^ b)
    (hrough : ∀ i, ∀ p ∈ (L i t).primeFactors, z ≤ (p : ℝ)) :
    tupleSieveWeight Finset.univ D L coeff t ≤ ((2 : ℝ) ^ (b * Fintype.card ι) * C) ^ 2 := by
  classical
  let U := D.filter fun d ↦ ∀ i ∈ (Finset.univ : Finset ι), d i ∣ L i t
  let V (i : ι) := (L i t).divisors.filter Squarefree
  have hsub : U ⊆ Fintype.piFinset V := by
    intro d hd
    have hh := Finset.mem_filter.mp hd
    exact
      Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hh.2 i (Finset.mem_univ _), (hL i).1.ne'⟩, hD d hh.1 i⟩
  have hcard : U.card ≤ 2 ^ (b * Fintype.card ι) := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Fintype.card_piFinset, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
    apply Finset.prod_le_prod
    intro i _
    dsimp only [V]
    rw [squarefree_divisors_card (hL i).1]
    exact
      Nat.pow_le_pow_right (by decide) (rough_prime_factors_card (hL i).1 hz (hL i).2 (hrough i))
  have hm : |(∑ d ∈ U, coeff d)| ≤ (2 : ℝ) ^ (b * Fintype.card ι) * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _d ∈ U, C := Finset.sum_le_sum fun d hd ↦ hc d (Finset.mem_filter.mp hd).1
      _ = (U.card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC
  have hs := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hs
  unfold tupleSieveWeight
  convert hs using 3
  exact @Finset.filter_congr_decidable _ _ _ _ _

/-- Bound the bad mass from having any tested small divisor by the
sum of the separate divisor-detection moments. Each detected parameter
contributes its nonnegative sieve weight to at least one such moment. -/
public theorem tuple_small_factor_mass_le {ι : Type*} (I : Finset ι) (D : Finset (ι → ℕ))
    (L : ι → ℕ → ℕ) (coeff : (ι → ℕ) → ℝ) (T P : Finset ℕ) :
    (∑ t ∈ T with ∃ i ∈ I, ∃ p ∈ P, p ∣ L i t, tupleSieveWeight I D L coeff t) ≤
      ∑ i ∈ I, ∑ p ∈ P, ∑ t ∈ T with p ∣ L i t, tupleSieveWeight I D L coeff t := by
  let w := tupleSieveWeight I D L coeff
  simp only [Finset.sum_filter]
  have hre :
    (∑ i ∈ I, ∑ p ∈ P, ∑ t ∈ T, if p ∣ L i t then w t else 0) =
      ∑ t ∈ T, ∑ i ∈ I, ∑ p ∈ P, if p ∣ L i t then w t else 0 := by
    calc
      _ = ∑ i ∈ I, ∑ t ∈ T, ∑ p ∈ P, if p ∣ L i t then w t else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  change (∑ t ∈ T, if ∃ i ∈ I, ∃ p ∈ P, p ∣ L i t then w t else 0) ≤ _
  rw [hre]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hw : 0 ≤ w t := tuple_sieve_weight_nonneg I D L coeff t
  by_cases h : ∃ i ∈ I, ∃ p ∈ P, p ∣ L i t
  · rw [ite_eq_left h]
    obtain ⟨i, hi, p, hp, hd⟩ := h
    have hp' :=
      Finset.single_le_sum (f := fun p ↦ if p ∣ L i t then w t else 0)
        (fun q _ ↦ ite_nonneg hw le_rfl) hp
    rw [ite_eq_left hd] at hp'
    exact
      hp'.trans
        (Finset.single_le_sum (f := fun i ↦ ∑ p ∈ P, if p ∣ L i t then w t else 0)
          (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ ite_nonneg hw le_rfl)) hi)
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ite_nonneg hw le_rfl

/-- Extract five simultaneous primes from a squarefree tuple weight.
The loss estimate may sum the moments detecting individual small prime
divisors. On the remaining parameters the pointwise weight bound comes
from the roughness and size of the values of the forms. -/
public theorem five_count_of_rough_tuple_moments {ι : Type*} [Fintype ι] (D : Finset (ι → ℕ))
    (L : ι → ℕ → ℕ) (coeff : (ι → ℕ) → ℝ) (T P : Finset ℕ) {b : ℕ} {z C X : ℝ}
    (hk : 0 < Fintype.card ι) (hz : 1 < z) (hC : 0 < C) (hc : ∀ d ∈ D, |coeff d| ≤ C)
    (hD : ∀ d ∈ D, ∀ i, Squarefree (d i)) (hL : ∀ t ∈ T, ∀ i, 0 < L i t ∧ (L i t : ℝ) ≤ z ^ b)
    (hP : ∀ t ∈ T, ∀ i, ∀ p ∈ (L i t).primeFactors, (p : ℝ) < z → p ∈ P)
    (hm :
      let w := tupleSieveWeight Finset.univ D L coeff
      let hits (t : ℕ) := (Finset.univ.filter fun i ↦ (L i t).Prime).card
      let k := Fintype.card ι
      let W := ((2 : ℝ) ^ (b * k) * C) ^ 2
      X * ((k : ℝ) * W) + 4 * (∑ t ∈ T, w t) +
          (k : ℝ) * (∑ i : ι, ∑ p ∈ P, ∑ t ∈ T with p ∣ L i t, w t) ≤
        ∑ t ∈ T, w t * hits t) :
    X ≤ ((T.filter (fun t ↦ 5 ≤ (Finset.univ.filter fun i ↦ (L i t).Prime).card)).card : ℝ) := by
  let w := tupleSieveWeight Finset.univ D L coeff
  let bad (t : ℕ) := ∃ i ∈ (Finset.univ : Finset ι), ∃ p ∈ P, p ∣ L i t
  let hits (t : ℕ) := (Finset.univ.filter fun i ↦ (L i t).Prime).card
  let W := ((2 : ℝ) ^ (b * Fintype.card ι) * C) ^ 2
  have hW : 0 < W := pow_pos (mul_pos (pow_pos zero_lt_two _) hC) 2
  have hcap (t : ℕ) (ht : t ∈ T) (ht' : ¬bad t) : w t ≤ W := by
    refine rough_tuple_weight_le D L coeff hz hC.le hc hD (hL t ht) (fun i p hp ↦ ?_)
    exact
      le_of_not_gt fun hp' ↦
        ht' ⟨i, Finset.mem_univ _, p, hP t ht i p hp hp', (Nat.mem_primeFactors.mp hp).2.1⟩
  refine
    five_count_of_penalized_moments T hits w bad hk hW
      (fun t _ ↦ tuple_sieve_weight_nonneg Finset.univ D L coeff t)
      (fun _ _ ↦ (Finset.card_filter_le _ _).trans_eq Finset.card_univ)
      (fun t ht ht' _ ↦ hcap t ht ht') ?_
  have hloss :=
    mul_le_mul_of_nonneg_left (tuple_small_factor_mass_le Finset.univ D L coeff T P)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  exact (add_le_add (le_refl _) hloss).trans hm

end PseudoPrime.AnalyticNumberTheory.AGP
