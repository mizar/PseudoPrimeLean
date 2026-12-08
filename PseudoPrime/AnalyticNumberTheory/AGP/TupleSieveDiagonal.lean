/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveEuler

/-! # Euler convolution for the complete Maynard diagonal -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Outside the zero vector, a nonzero local weight specifies one unit
vector and a nonzero coefficient at that position. -/
private theorem squarefree_euler_weight_support {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ)
    {v : ι → ℕ} (hv : v ≠ 0) (h : squarefreeEulerWeight α v ≠ 0) :
    ∃ i, v = (fun j ↦ if j = i then 1 else 0) ∧ α i ≠ 0 := by
  by_contra hn
  apply h
  rw [squarefree_euler_weight_eq, ite_eq_right hv, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split
  · rename_i he
    by_contra hα
    exact hn ⟨i, he, hα⟩
  · rfl

/-- Nonzero squarefree Euler weights on the prime support of a
positive tuple recover a squarefree product and a coordinate
assignment with nonzero local coefficients. -/
public theorem squarefree_euler_tuple_decode {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ℕ → ι → ℝ)
    {r : ι → ℕ} (hr : ∀ i, r i ≠ 0)
    (hw :
      ∀ p ∈ (∏ i, r i).primeFactors,
        squarefreeEulerWeight (α p) (fun i ↦ (r i).factorization p) ≠ 0) :
    let n := ∏ i, r i
    Squarefree n ∧
      ∃ a : ↥n.primeFactors → ι, (∀ p, α p.val (a p) ≠ 0) ∧ primeAssignmentTuple a = r := by
  classical
  intro n
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr i
  have hP : ∀ p ∈ n.primeFactors, p.Prime := fun _ hp ↦ (Nat.mem_primeFactors.mp hp).1
  have hs (p : ℕ) : n.factorization p = ∑ i, (r i).factorization p :=
    Nat.factorization_prod_apply (fun i _ ↦ hr i)
  have hcoord (p : ℕ) (hp : p ∈ n.primeFactors) :
    ∃ i, (fun j ↦ (r j).factorization p) = (fun j ↦ if j = i then 1 else 0) ∧ α p i ≠ 0 := by
    have hne : (fun j ↦ (r j).factorization p) ≠ 0 := by
      obtain ⟨i, _, hi⟩ :=
        ((hP p hp).prime.dvd_finsetProd_iff _).mp (Nat.mem_primeFactors.mp hp).2.1
      exact fun h ↦ ((hP p hp).factorization_pos_of_dvd (hr i) hi).ne' (congrFun h i)
    obtain ⟨i, he, hα⟩ := squarefree_euler_weight_support _ hne (hw p hp)
    exact ⟨i, he, hα⟩
  have hsq : Squarefree n :=
    Nat.squarefree_of_factorization_le_one hn fun p ↦ by
      by_cases hp : p ∈ n.primeFactors
      · obtain ⟨i, he, _⟩ := hcoord p hp
        rw [hs p]
        change (∑ j, (fun j ↦ (r j).factorization p) j) ≤ 1
        rw [he, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
      · by_cases hpp : p.Prime
        · rw [Nat.factorization_eq_zero_of_not_dvd
              (fun h ↦ hp (Nat.mem_primeFactors.mpr ⟨hpp, h, hn⟩))]
          exact Nat.zero_le _
        · rw [Nat.factorization_eq_zero_of_not_prime n hpp]
          exact Nat.zero_le _
  let a (p : ↥n.primeFactors) := (hcoord p p.property).choose
  have ha (p : ↥n.primeFactors) := (hcoord p p.property).choose_spec
  have hsqa (i : ι) : Squarefree (primeAssignmentTuple a i) :=
    hsq.squarefree_of_dvd
      (by
        have hd := Finset.dvd_prod_of_mem (primeAssignmentTuple a) (Finset.mem_univ i)
        rw [prime_assignment_prod a, Nat.prod_primeFactors_of_squarefree hsq] at hd
        exact hd)
  have he : primeAssignmentTuple a = r := by
    funext i
    rw [← Nat.prod_primeFactors_of_squarefree (hsqa i), ←
      Nat.prod_primeFactors_of_squarefree
        (hsq.squarefree_of_dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ i)))]
    congr 1
    ext p
    rw [prime_assignment_mem_factors a hP]
    refine ⟨fun ⟨hp, hi⟩ ↦ ?_, fun hi ↦ ?_⟩
    · have h := congrFun (ha ⟨p, hp⟩).1 i
      rw [ite_eq_left hi.symm] at h
      exact
        Nat.mem_primeFactors.mpr
          ⟨hP p hp,
            Nat.dvd_of_factorization_pos
              (by
                rw [h]; exact Nat.one_ne_zero),
            hr i⟩
    · have hp := Nat.primeFactors_mono (Finset.dvd_prod_of_mem r (Finset.mem_univ i)) hn hi
      refine ⟨hp, ?_⟩
      have ha' := congrFun (ha ⟨p, hp⟩).1 i
      have hp' := (hP p hp).factorization_pos_of_dvd (hr i) (Nat.mem_primeFactors.mp hi).2.1
      by_contra h
      rw [ite_eq_right (Ne.symm h)] at ha'
      exact hp'.ne' ha'
  exact ⟨hsq, a, fun p ↦ (ha p).2, he⟩

/-- A tuple of positive coordinates is admissible when the product is
in range and each prime of that product has a nonzero Euler weight. -/
private theorem maynard_input_of_euler_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B r : ι → ℕ} {W R : ℕ} (hAB : ∀ i, (A i).Coprime (B i)) (hr : ∀ i, r i ≠ 0)
    (hR : (∏ i, r i) ≤ R)
    (hw :
      ∀ p ∈ (∏ i, r i).primeFactors,
        squarefreeEulerWeight (maynardEulerAlpha A B W p) (fun i ↦ (r i).factorization p) ≠ 0) :
    r ∈ maynardAffineInput A B W R := by
  obtain ⟨hsq, a, ha, he⟩ := squarefree_euler_tuple_decode (maynardEulerAlpha A B W) hr hw
  let n := ∏ i, r i
  have hc (p : ↥n.primeFactors) :
    2 * Fintype.card ι < p.val ∧
      W.Coprime p.val ∧ a p ∈ sievePrimeChoices Finset.univ A B p.val := by
    by_contra h
    have h' := ha p
    rw [maynardEulerAlpha, ite_eq_right h] at h'
    exact h' rfl
  have hW : W.Coprime n :=
    Nat.coprime_of_dvd fun p hp hWp hn ↦
      have hq := Nat.mem_primeFactors.mpr ⟨hp, hn, hsq.ne_zero⟩
      (hp.coprime_iff_not_dvd.mp (hc ⟨p, hq⟩).2.1.symm) hWp
  have hin :=
    maynard_input_of_assignment A B hAB hsq hR hW (fun p hp ↦ (hc ⟨p, hp⟩).1) (a := a)
      (fun p ↦ (hc p).2.2)
  exact he ▸ hin

/-- Extra primes outside a positive tuple's support have local weight one,
so the product can use a common prime set for all tuples in a box. -/
public theorem euler_weight_eq_one_off {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℕ}
    (hr : ∀ i, r i ≠ 0) {p : ℕ} (hp : p ∉ (∏ i, r i).primeFactors) (α : ι → ℝ) :
    squarefreeEulerWeight α (fun i ↦ (r i).factorization p) = 1 := by
  have hn : (∏ i, r i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr i
  have hzero : (fun i ↦ (r i).factorization p) = 0 := by
    funext i
    have hi : p ∉ (r i).primeFactors := fun h ↦
      hp (Nat.primeFactors_mono (Finset.dvd_prod_of_mem r (Finset.mem_univ i)) hn h)
    exact Finsupp.notMem_support_iff.mp hi
  rw [hzero, squarefree_euler_weight_eq, ite_eq_left rfl]
  refine (add_eq_left.mpr (Finset.sum_eq_zero fun i _ ↦ ?_))
  have hi : (0 : ι → ℕ) ≠ fun j ↦ if j = i then 1 else 0 := by
    intro h
    exact Nat.zero_ne_one ((congrFun h i).trans (ite_eq_left rfl))
  exact ite_eq_right hi

/-- On positive tuples in the product range, a product over any common
prime set agrees with the diagonal denominator on the affine input
and is zero off that input. -/
public theorem maynard_euler_weight_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι] {A B r : ι → ℕ}
    {W R : ℕ} (hAB : ∀ i, (A i).Coprime (B i)) (hr : ∀ i, r i ≠ 0) (hR : (∏ i, r i) ≤ R)
    {P : Finset ℕ} (hP : (∏ i, r i).primeFactors ⊆ P) [Decidable (r ∈ maynardAffineInput A B W R)] :
    (∏ p ∈ P, squarefreeEulerWeight (maynardEulerAlpha A B W p) (fun i ↦ (r i).factorization p)) =
      if r ∈ maynardAffineInput A B W R then
        1 / (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ)
      else 0 := by
  rw [← Finset.prod_subset hP (fun p _ hp ↦ euler_weight_eq_one_off hr hp _)]
  split
  · exact (maynard_diagonal_weight_euler ‹_›).symm
  · rename_i hn
    by_contra h
    exact
      hn (maynard_input_of_euler_support hAB hr hR (fun p hp ↦ Finset.prod_ne_zero_iff.mp h p hp))

/-- Reconstruction from exponents over a fixed prime set returns the
chosen exponent at each of those primes. -/
private theorem factorization_prime_matrix {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (e : ↥P → ℕ)
    (p : ↥P) : (∏ q : ↥P, q.val ^ e q).factorization p.val = e p := by
  rw [Nat.factorization_prod_apply (S := (Finset.univ : Finset ↥P))
      (fun q _ ↦ pow_ne_zero _ (hP q q.property).ne_zero)]
  rw [Finset.sum_eq_single p (fun q _ hqp ↦ ?_) (fun h ↦ (h (Finset.mem_univ p)).elim)]
  · exact Nat.factorization_pow_self (hP p p.property)
  · rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd]
    · exact nsmul_zero _
    · intro hd
      exact
        hqp
          (Subtype.ext
            (((Nat.prime_dvd_prime_iff_eq (hP _ p.property) (hP _ q.property)).mp hd).symm))

/-- On a common finite set of primes, an exponent subvector specifies a
divisor of the given integer. The complementary vector gives its
quotient and the two factors reconstruct the original integer. -/
private theorem prime_box_split {P : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (hs : n.primeFactors ⊆ P)
    (e : ↥P → ℕ) (he : ∀ p, e p ≤ n.factorization p.val) :
    (∏ p : ↥P, p.val ^ e p) * (∏ p : ↥P, p.val ^ (n.factorization p.val - e p)) = n := by
  rw [← Finset.prod_mul_distrib]
  have h :
    (∏ p : ↥P, p.val ^ e p * p.val ^ (n.factorization p.val - e p)) =
      ∏ p : ↥P, p.val ^ n.factorization p.val := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← pow_add, Nat.add_sub_of_le (he p)]
  rw [h]
  calc
    _ = ∏ p ∈ P, p ^ n.factorization p := Finset.prod_coe_sort P _
    _ = _ :=
      (Finset.prod_subset hs
            (fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, pow_zero])).symm.trans
        (Nat.prod_primeFactors_pow_factorization hn).symm

/-- Local corrections with an entry at least three contribute zero.
The exact matrix convolution can therefore use a fixed box together
with an indicator for the bound by the input exponent. -/
private theorem euler_matrix_conv_box {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (v : κ → ι → ℕ) (x : κ → ℝ) (α : κ → ι → ℝ) :
    let D := Fintype.piFinset (fun _ : κ ↦ Fintype.piFinset (fun _ : ι ↦ Finset.range 3))
    (∏ p, squarefreeEulerWeight (α p) (v p)) =
      ∑ e ∈ D with (∀ p i, e p i ≤ v p i),
        (∏ p, squarefreeEulerCorrection (x p) (α p) (e p)) * ∏ p, ∏ i, (x p) ^ (v p i - e p i) := by
  intro D
  let E := Fintype.piFinset (fun p : κ ↦ Fintype.piFinset (fun i ↦ Finset.range (v p i + 1)))
  let f (e : κ → ι → ℕ) :=
    (∏ p, squarefreeEulerCorrection (x p) (α p) (e p)) * ∏ p, ∏ i, (x p) ^ (v p i - e p i)
  rw [euler_matrix_convolution v x α]
  change (∑ e ∈ E, f e) = ∑ e ∈ D.filter (fun e ↦ ∀ p i, e p i ≤ v p i), f e
  symm
  apply Finset.sum_subset
  · intro e he
    rw [Finset.mem_filter] at he
    exact
      Fintype.mem_piFinset.mpr fun p ↦
        Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (he.2 p i))
  · intro e he hnot
    have hle (p : κ) (i : ι) : e p i ≤ v p i :=
      Nat.le_of_lt_succ
        (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp he p) i))
    rw [Finset.mem_filter] at hnot
    have hbad : ¬∀ p i, e p i < 3 := fun h ↦
      hnot
        ⟨Fintype.mem_piFinset.mpr fun p ↦
            Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (h p i),
          hle⟩
    obtain ⟨p, hp⟩ := not_forall.mp hbad
    obtain ⟨i, hi⟩ := not_forall.mp hp
    exact
      mul_eq_zero.mpr
        (Or.inl
          (Finset.prod_eq_zero (Finset.mem_univ p)
            (squarefree_euler_correction_zero _ _ _ (i := i) (Nat.le_of_not_gt hi))))

/-- Recover the harmonic factor of a tuple for a fixed correction matrix.
The summation ranges correspond by dividing off the specified prime
powers from each coordinate. -/
private theorem prime_box_sum_split {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {R : ℕ} (hcover : ∀ p, p.Prime → p ≤ R → p ∈ P) (e : ↥P → ι → ℕ)
    (f : (ι → ℕ) → ℝ) :
    let B := Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 R)
    let s (i : ι) := ∏ p : ↥P, p.val ^ e p i
    let S := B.filter fun r ↦ (∏ i, r i) ≤ R ∧ ∀ p i, e p i ≤ (r i).factorization p.val
    (∑ r ∈ S, f r * ∏ p : ↥P, ∏ i, (1 / (p.val : ℝ)) ^ ((r i).factorization p.val - e p i)) =
      ∑ b ∈ B with (∏ i, s i * b i) ≤ R, f (fun i ↦ s i * b i) / ((∏ i, b i : ℕ) : ℝ) := by
  intro B s S
  let q (r : ι → ℕ) (i : ι) := ∏ p : ↥P, p.val ^ ((r i).factorization p.val - e p i)
  let u (b : ι → ℕ) (i : ι) := s i * b i
  have hprod (v : ↥P → ℕ) : 0 < ∏ p : ↥P, p.val ^ v p :=
    Nat.pos_of_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (hP _ p.property).ne_zero)
  have hq (r : ι → ℕ) (hr : r ∈ S) : u (q r) = r := by
    funext i
    obtain ⟨hb, _, he⟩ := Finset.mem_filter.mp hr
    have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb i)
    exact
      prime_box_split (Nat.ne_of_gt hi.1)
        (fun p hp ↦
          hcover p (Nat.mem_primeFactors.mp hp).1
            ((Nat.le_of_dvd (Nat.zero_lt_of_lt hi.1) (Nat.mem_primeFactors.mp hp).2.1).trans hi.2))
        (fun p ↦ e p i) (fun p ↦ he p i)
  have hb (b : ι → ℕ) (h : b ∈ B) (i : ι) : 0 < b i :=
    (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h i)).1
  have hfac (b : ι → ℕ) (h : b ∈ B) (p : ↥P) (i : ι) :
    (u b i).factorization p.val = e p i + (b i).factorization p.val := by
    dsimp only [u]
    rw [Nat.factorization_mul (hprod _).ne' (hb b h i).ne', Finsupp.add_apply,
      factorization_prime_matrix hP]
  apply Finset.sum_bij (fun r _ ↦ q r)
  · intro r hr
    rw [Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨hprod _, ?_⟩, ?_⟩
    · have hd : q r i ∣ r i := ⟨s i, (congrFun (hq r hr) i).symm.trans (Nat.mul_comm _ _)⟩
      have hi := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hr).1 i))
      exact (Nat.le_of_dvd hi.1 hd).trans hi.2
    · change (∏ i, u (q r) i) ≤ R
      rw [hq r hr]
      exact (Finset.mem_filter.mp hr).2.1
  · intro r hr r' hr' h
    exact (hq r hr).symm.trans ((congrArg u h).trans (hq r' hr'))
  · intro b hb'
    rw [Finset.mem_filter] at hb'
    obtain ⟨hbB, hbR⟩ := hb'
    have hu : u b ∈ S := by
      refine
        Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦
              Finset.mem_Icc.mpr ⟨Nat.mul_pos (hprod _) (hb b hbB i), ?_⟩,
            hbR, fun p i ↦ (hfac b hbB p i).symm ▸ Nat.le_add_right _ _⟩
      exact
        (Nat.le_of_dvd (Finset.prod_pos (fun j _ ↦ Nat.mul_pos (hprod _) (hb b hbB j)))
              (Finset.dvd_prod_of_mem (u b) (Finset.mem_univ i))).trans
          hbR
    refine ⟨u b, hu, funext fun i ↦ ?_⟩
    have hh := congrFun (hq (u b) hu) i
    exact Nat.eq_of_mul_eq_mul_left (hprod _) hh
  · intro r hr
    have hf : f (u (q r)) = f r := congrArg f (hq r hr)
    change f r * _ = f (u (q r)) / ((∏ i, q r i : ℕ) : ℝ)
    rw [hf, div_eq_mul_one_div, Finset.prod_comm]
    simp only [q, Nat.cast_prod, Nat.cast_pow, Finset.prod_div_distrib, Finset.prod_const_one,
      one_div_pow]

/-- Every affine input belongs to the positive box and meets the product cutoff. -/
private theorem maynard_input_in_product_box {ι : Type*} [Fintype ι] {A B r : ι → ℕ} {W R : ℕ}
    (hr : r ∈ maynardAffineInput A B W R) : (∀ i, r i ∈ Finset.Icc 1 R) ∧ (∏ i, r i) ≤ R := by
  classical
  obtain ⟨hb, _, hR, _⟩ := Finset.mem_filter.mp hr
  exact ⟨Fintype.mem_piFinset.mp hb, hR⟩

/-- Expand a squarefree Euler weight against any test function on the
positive tuple box of total product at most `R`. The complementary
exponents give a harmonic sum with the same product cutoff. -/
public theorem squarefree_euler_harmonic_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {R : ℕ} (hcover : ∀ p, p.Prime → p ≤ R → p ∈ P) (α : ℕ → ι → ℝ)
    (f : (ι → ℕ) → ℝ) :
    let Bx := Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 R)
    let D := Fintype.piFinset (fun _ : ↥P ↦ Fintype.piFinset (fun _ : ι ↦ Finset.range 3))
    let s (e : ↥P → ι → ℕ) (i : ι) := ∏ p : ↥P, p.val ^ e p i
    (∑ r ∈ Bx with (∏ i, r i) ≤ R,
        f r * ∏ p ∈ P, squarefreeEulerWeight (α p) (fun i ↦ (r i).factorization p)) =
      ∑ e ∈ D,
        (∏ p : ↥P, squarefreeEulerCorrection (1 / (p.val : ℝ)) (α p.val) (e p)) *
          ∑ b ∈ Bx with (∏ i, s e i * b i) ≤ R, f (fun i ↦ s e i * b i) / ((∏ i, b i : ℕ) : ℝ) := by
  intro Bx D s
  let T := Bx.filter fun r ↦ (∏ i, r i) ≤ R
  let c (e : ↥P → ι → ℕ) := ∏ p : ↥P, squarefreeEulerCorrection (1 / (p.val : ℝ)) (α p.val) (e p)
  let E (r : ι → ℕ) (e : ↥P → ι → ℕ) : Prop := ∀ p i, e p i ≤ (r i).factorization p.val
  let g (r : ι → ℕ) (e : ↥P → ι → ℕ) :=
    ∏ p : ↥P, ∏ i, (1 / (p.val : ℝ)) ^ ((r i).factorization p.val - e p i)
  have hpt (r : ι → ℕ) (_ : r ∈ T) :
    f r * (∏ p ∈ P, squarefreeEulerWeight (α p) (fun i ↦ (r i).factorization p)) =
      ∑ e ∈ D, if E r e then c e * (f r * g r e) else 0 := by
    rw [←
      Finset.prod_coe_sort P (fun p ↦ squarefreeEulerWeight (α p) (fun i ↦ (r i).factorization p))]
    rw [euler_matrix_conv_box (fun (p : ↥P) i ↦ (r i).factorization p.val) (fun p ↦ 1 / (p.val : ℝ))
        (fun p ↦ α p.val)]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change (if E r e then f r * (c e * g r e) else 0) = (if E r e then c e * (f r * g r e) else 0)
    by_cases h : E r e
    · simp only [ite_eq_left h, mul_left_comm]
    · simp only [ite_eq_right h]
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have he (r : ι → ℕ) :
    (if E r e then c e * (f r * g r e) else 0) = c e * (if E r e then f r * g r e else 0) := by
    split <;> simp only [*, mul_zero]
  simp only [he]
  rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
  exact congrArg (c e * ·) (prime_box_sum_split hP hcover e f)

/-- The affine diagonal sum is a finite Euler correction sum of shifted
harmonic box sums. A profile supported on the product cutoff absorbs
the cutoff after the change of variables. -/
public theorem maynard_diagonal_euler_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    {W R : ℕ} (hAB : ∀ i, (A i).Coprime (B i)) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hcover : ∀ p, p.Prime → p ≤ R → p ∈ P) (f : (ι → ℕ) → ℝ)
    (hf : ∀ r, (∀ i, 0 < r i) → R < (∏ i, r i) → f r = 0) :
    let Bx := Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 R)
    let D := Fintype.piFinset (fun _ : ↥P ↦ Fintype.piFinset (fun _ : ι ↦ Finset.range 3))
    (∑ r ∈ maynardAffineInput A B W R,
        f r / (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ)) =
      ∑ e ∈ D,
        (∏ p : ↥P,
            squarefreeEulerCorrection (1 / (p.val : ℝ)) (maynardEulerAlpha A B W p.val) (e p)) *
          ∑ b ∈ Bx, f (fun i ↦ (∏ p : ↥P, p.val ^ e p i) * b i) / ((∏ i, b i : ℕ) : ℝ) := by
  intro Bx D
  let T := Bx.filter fun r ↦ (∏ i, r i) ≤ R
  let a (r : ι → ℕ) := 1 / (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ)
  classical
  have hsub : maynardAffineInput A B W R ⊆ T := fun _ h ↦
    let ⟨hb, hR⟩ := maynard_input_in_product_box h
    Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hb, hR⟩
  have hbox :
    (∑ r ∈ maynardAffineInput A B W R,
        f r / (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ)) =
      ∑ r ∈ T, if r ∈ maynardAffineInput A B W R then f r * a r else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext r
      exact ⟨fun h ↦ Finset.mem_filter.mpr ⟨hsub h, h⟩, fun h ↦ (Finset.mem_filter.mp h).2⟩
    · exact fun _ _ ↦ div_eq_mul_one_div _ _
  have hpt (r : ι → ℕ) (hr : r ∈ T) :
    (if r ∈ maynardAffineInput A B W R then f r * a r else 0) =
      f r *
        ∏ p ∈ P,
          squarefreeEulerWeight (maynardEulerAlpha A B W p) (fun i ↦ (r i).factorization p) := by
    have hR := Finset.mem_filter.mp hr |>.2
    have hr0 (i : ι) : r i ≠ 0 :=
      Nat.ne_of_gt (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ((Finset.mem_filter.mp hr).1) i)).1
    have hs : (∏ i, r i).primeFactors ⊆ P := fun p hp ↦
      have hp' := Nat.mem_primeFactors.mp hp
      hcover p hp'.1 ((Nat.le_of_dvd (Nat.pos_of_ne_zero hp'.2.2) hp'.2.1).trans hR)
    rw [maynard_euler_weight_eq_ite hAB hr0 hR hs]
    split <;> simp only [*, a, mul_zero]
  rw [hbox, Finset.sum_congr rfl hpt, squarefree_euler_harmonic_sum hP hcover]
  refine Finset.sum_congr rfl fun e _ ↦ congrArg (_ * ·) ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  split
  · rfl
  · rename_i hn
    have hpos (i : ι) : 0 < (∏ p : ↥P, p.val ^ e p i) * b i :=
      Nat.mul_pos (Finset.prod_pos fun p _ ↦ pow_pos (hP p p.property).pos _)
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb i)).1
    rw [hf _ hpos (lt_of_not_ge hn), zero_div]

/-- Finite weighted averaging preserves a pointwise bound on the
difference between a signed sum and its frozen term. -/
private theorem sum_div_shift_error {σ τ : Type*} (M : Finset σ) (B : Finset τ) (a : σ → ℝ)
    (f : σ → τ → ℝ) (g q : τ → ℝ) (J U : ℝ) (hq : ∀ b ∈ B, 0 ≤ q b)
    (h : ∀ b ∈ B, |(∑ e ∈ M, a e * f e b) - J * g b| ≤ U) :
    |(∑ e ∈ M, a e * ∑ b ∈ B, f e b / q b) - J * (∑ b ∈ B, g b / q b)| ≤ U * ∑ b ∈ B, 1 / q b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
  simp only [← mul_div_assoc, ← Finset.sum_div, ← sub_div, abs_div, abs_of_nonneg (hq b hb),
    mul_one]
  exact div_le_div_of_nonneg_right (h b hb) (hq b hb)

/-- Compare the complete diagonal sum with a signed Euler product times
the unrestricted harmonic box sum. The error is the harmonic mass of
the box times the absolute first logarithmic correction bound. -/
public theorem maynard_diagonal_harmonic_error_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K : NNReal,
      ∀ (A B : ι → ℕ) (W : ℕ),
        (∀ i, (A i).Coprime (B i)) →
          ∀ (P : Finset ℕ),
            (∀ p ∈ P, p.Prime) →
              ∀ (good : ℕ → Prop) [DecidablePred good],
                (∀ p,
                    good p →
                      2 * Fintype.card ι < p ∧
                        W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) →
                  ∀ {R : ℕ},
                    1 < R →
                      (∀ p, p.Prime → p ≤ R → p ∈ P) →
                        let Bx := Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 R)
                        let D := Fintype.piFinset (fun _ : ι ↦ Finset.range 3)
                        let C (p : ↥P) (v : ι → ℕ) :=
                          squarefreeEulerCorrection (1 / (p.val : ℝ))
                            (maynardEulerAlpha A B W p.val) v
                        let δ (p : ↥P) :=
                          3 ^ Fintype.card ι * (1 + 2 * (Fintype.card ι : ℝ)) *
                            (1 / (p.val : ℝ)) ^ (if good p.val then 2 else 1)
                        |(∑ r ∈ maynardAffineInput A B W R,
                                maynardLogSample R r ^ 2 /
                                  (sieveLocalDenom (affineSieveRootCount Finset.univ A B)
                                      (∏ i, r i) :
                                    ℝ)) -
                              (∏ p : ↥P, ∑ v ∈ D, C p v) *
                                (∑ b ∈ Bx, maynardLogSample R b ^ 2 / ((∏ i, b i : ℕ) : ℝ))| ≤
                          (K : ℝ) / Real.log R *
                            (Real.exp (∑ p, δ p) *
                              ∑ p, (2 * Fintype.card ι * Real.log p.val) * δ p) *
                            ∑ b ∈ Bx, (1 : ℝ) / ((∏ i, b i : ℕ) : ℝ) := by
  obtain ⟨K, hK⟩ := maynard_euler_sample_error_uniform (ι := ι)
  refine ⟨K, ?_⟩
  intro A B W hAB P hP good _ hg R hR hc Bx D C δ
  let M := Fintype.piFinset (fun _ : ↥P ↦ D)
  let f (r : ι → ℕ) := maynardLogSample R r ^ 2
  let q (b : ι → ℕ) := ((∏ i, b i : ℕ) : ℝ)
  let a (e : ↥P → ι → ℕ) := ∏ p, C p (e p)
  let s (e : ↥P → ι → ℕ) (b : ι → ℕ) (i : ι) := (∏ p : ↥P, p.val ^ e p i) * b i
  let J := ∏ p : ↥P, ∑ v ∈ D, C p v
  let U :=
    (K : ℝ) / Real.log R * (Real.exp (∑ p, δ p) * ∑ p, (2 * Fintype.card ι * Real.log p.val) * δ p)
  have hf (r : ι → ℕ) (hr : ∀ i, 0 < r i) (hr' : R < ∏ i, r i) : f r = 0 := by
    simp only [f, maynardLogSample, maynard_profile_eq_zero_of_prod hR hr hr'.le,
      zero_pow (by decide : 2 ≠ 0)]
  have hconv :
    (∑ r ∈ maynardAffineInput A B W R,
        f r / (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ)) =
      ∑ e ∈ M, a e * ∑ b ∈ Bx, f (s e b) / q b :=
    maynard_diagonal_euler_sum A B (W := W) hAB P hP hc f hf
  rw [hconv]
  exact
    sum_div_shift_error M Bx a (fun e b ↦ f (s e b)) f q J U (fun b _ ↦ Nat.cast_nonneg (∏ i, b i))
      (fun b hb ↦ by
        have hpos (i : ι) : 0 < b i := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb i)).1
        have hs (e : ↥P → ι → ℕ) : (fun i ↦ b i * ∏ p : ↥P, p.val ^ e p i) = s e b :=
          funext fun i ↦ Nat.mul_comm _ _
        simpa only [hs] using hK A B W hAB P hP good hg hR b hpos)

/-- Specialize the uniform comparison to fixed affine data and a
fixed finite prime set. -/
public theorem maynard_diagonal_harmonic_error {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W : ℕ) (hAB : ∀ i, (A i).Coprime (B i)) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (good : ℕ → Prop) [DecidablePred good]
    (hg :
      ∀ p,
        good p → 2 * Fintype.card ι < p ∧ W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) :
    ∃ K : NNReal,
      ∀ {R : ℕ},
        1 < R →
          (∀ p, p.Prime → p ≤ R → p ∈ P) →
            let Bx := Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 R)
            let D := Fintype.piFinset (fun _ : ι ↦ Finset.range 3)
            let C (p : ↥P) (v : ι → ℕ) :=
              squarefreeEulerCorrection (1 / (p.val : ℝ)) (maynardEulerAlpha A B W p.val) v
            let δ (p : ↥P) :=
              3 ^ Fintype.card ι * (1 + 2 * (Fintype.card ι : ℝ)) *
                (1 / (p.val : ℝ)) ^ (if good p.val then 2 else 1)
            |(∑ r ∈ maynardAffineInput A B W R,
                    maynardLogSample R r ^ 2 /
                      (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ)) -
                  (∏ p : ↥P, ∑ v ∈ D, C p v) *
                    (∑ b ∈ Bx, maynardLogSample R b ^ 2 / ((∏ i, b i : ℕ) : ℝ))| ≤
              (K : ℝ) / Real.log R *
                (Real.exp (∑ p, δ p) * ∑ p, (2 * Fintype.card ι * Real.log p.val) * δ p) *
                ∑ b ∈ Bx, (1 : ℝ) / ((∏ i, b i : ℕ) : ℝ) := by
  obtain ⟨K, hK⟩ := maynard_diagonal_harmonic_error_uniform (ι := ι)
  exact ⟨K, hK A B W hAB P hP good hg⟩

/-- At the last face of the positive integer box the squared profile is
zero. This transfers the logarithmic mesh comparison to the full box
used in the Euler convolution. -/
private theorem maynard_full_box_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : 0 < N) :
    let R := N + 1
    let f (b : ι → ℕ) := maynardLogSample R b ^ 2 / ((∏ i, b i : ℕ) : ℝ)
    (∑ b ∈ Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 R), f b) =
      ∑ b ∈ Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 N) with (∏ i, b i) ≤ R, f b := by
  intro R f
  symm
  refine Finset.sum_subset ?_ ?_
  · intro b hb
    refine Fintype.mem_piFinset.mpr fun i ↦ ?_
    have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hb).1 i)
    exact Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans (Nat.le_succ _)⟩
  · intro b hb hx
    have hb0 (i : ι) : 0 < b i := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb i)).1
    have hcut : R ≤ ∏ i, b i := by
      by_contra h
      have h' := Nat.lt_of_not_ge h
      apply hx
      refine
        Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨hb0 i, Nat.le_of_lt_succ ?_⟩, h'.le⟩
      exact
        (Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ hb0 j)
              (Finset.dvd_prod_of_mem b (Finset.mem_univ i))).trans_lt
          h'
    have hR : 1 < R := Nat.succ_lt_succ hN
    simp only [f, maynardLogSample, maynard_profile_eq_zero_of_prod hR hb0 hcut,
      zero_pow (by decide : 2 ≠ 0), zero_div]

/-- The complete harmonic box has mass at most one harmonic sum per
coordinate, bounded by one plus the logarithm of the cutoff. -/
public theorem harmonic_tuple_box_le {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℕ} (hR : 1 ≤ R) :
    (∑ b ∈ Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 R), (1 : ℝ) / ((∏ i, b i : ℕ) : ℝ)) ≤
      (1 + Real.log R) ^ Fintype.card ι := by
  have h (b : ι → ℕ) : (1 : ℝ) / ((∏ i, b i : ℕ) : ℝ) = ∏ i, 1 / (b i : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod]
  simp only [h]
  rw [Finset.sum_prod_piFinset (Finset.Icc 1 R) (fun (_ : ι) (q : ℕ) ↦ (1 : ℝ) / q),
    Finset.prod_const, Finset.card_univ]
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun q _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg q))
  simpa only [Nat.cast_one, one_pow, pow_one] using
    Arithmetic.prime_factor_weight_recip_sum_le hR (fun _ h ↦ h) 1

/-- The normalized concrete Maynard diagonal is approximated by the
profile integral multiplied by the finite signed Euler product. The
error consists of the shift error and logarithmic mesh error. -/
public theorem maynard_diagonal_euler_integral_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K L : NNReal,
      ∀ (A B : ι → ℕ) (W : ℕ),
        (∀ i, (A i).Coprime (B i)) →
          ∀ (P : Finset ℕ),
            (∀ p ∈ P, p.Prime) →
              ∀ (good : ℕ → Prop) [DecidablePred good],
                (∀ p,
                    good p →
                      2 * Fintype.card ι < p ∧
                        W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) →
                  ∀ N : ℕ,
                    0 < N →
                      (∀ p, p.Prime → p ≤ N + 1 → p ∈ P) →
                        let R := N + 1
                        let t := 1 / Real.log R
                        let δ (p : ↥P) :=
                          3 ^ Fintype.card ι * (1 + 2 * (Fintype.card ι : ℝ)) *
                            (1 / (p.val : ℝ)) ^ (if good p.val then 2 else 1)
                        let J :=
                          ∏ p : ↥P,
                            (1 + ∑ i, maynardEulerAlpha A B W p.val i) *
                              (1 - (1 : ℝ) / p.val) ^ Fintype.card ι
                        |(∑ r ∈ maynardAffineInput A B W R,
                                  maynardLogSample R r ^ 2 /
                                    (sieveLocalDenom (affineSieveRootCount Finset.univ A B)
                                        (∏ i, r i) :
                                      ℝ)) /
                                (Real.log R) ^ Fintype.card ι -
                              J * maynardProfileIntegral ι| ≤
                          (K : ℝ) * t *
                              (Real.exp (∑ p, δ p) *
                                ∑ p, (2 * Fintype.card ι * Real.log p.val) * δ p) *
                              (1 + t) ^ Fintype.card ι +
                            |J| * (((1 + t) ^ Fintype.card ι - 1) + (L : ℝ) * t) := by
  obtain ⟨K, hK⟩ := maynard_diagonal_harmonic_error_uniform (ι := ι)
  obtain ⟨L, hL⟩ := maynard_base_harmonic_integral (ι := ι)
  refine ⟨K, L, ?_⟩
  intro A B W hAB P hP good _ hg N hN hc R t δ J
  let X :=
    ∑ r ∈ maynardAffineInput A B W R,
      maynardLogSample R r ^ 2 /
        (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ)
  let H :=
    ∑ b ∈ Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 R),
      maynardLogSample R b ^ 2 / ((∏ i, b i : ℕ) : ℝ)
  let U := Real.exp (∑ p, δ p) * ∑ p, (2 * Fintype.card ι * Real.log p.val) * δ p
  let d := (Real.log R) ^ Fintype.card ι
  let E := ((1 + t) ^ Fintype.card ι - 1) + (L : ℝ) * t
  have hR : 1 < R := Nat.succ_lt_succ hN
  have hlog : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR)
  have hraw := hK A B W hAB P hP good hg hR hc
  simp only [squarefree_euler_correction_mass] at hraw
  have hraw' : |X - J * H| ≤ (K : ℝ) * t * U * (1 + Real.log R) ^ Fintype.card ι := by
    have hm : 0 ≤ (K : ℝ) * t * U := by
      refine mul_nonneg (mul_nonneg K.coe_nonneg (one_div_nonneg.mpr hlog.le)) ?_
      refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun p _ ↦ ?_)
      have hp := hP p p.property
      refine
        mul_nonneg
          (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
            (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)))
          ?_
      exact
        mul_nonneg
          (mul_nonneg (pow_nonneg (by norm_num only) _)
            (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _))))
          (pow_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) _)
    rw [← div_eq_mul_one_div] at hm ⊢
    exact hraw.trans (mul_le_mul_of_nonneg_left (harmonic_tuple_box_le hR.le) hm)
  have hmesh : |H / d - maynardProfileIntegral ι| ≤ E := by
    dsimp only [H, d, E]
    rw [maynard_full_box_eq hN]
    exact hL N hN
  have hscale : (1 + Real.log R) ^ Fintype.card ι / d = (1 + t) ^ Fintype.card ι := by
    rw [← div_pow, add_div, div_self hlog.ne', add_comm]
  change
    |X / d - J * maynardProfileIntegral ι| ≤ (K : ℝ) * t * U * (1 + t) ^ Fintype.card ι + |J| * E
  rw [show
      X / d - J * maynardProfileIntegral ι =
        (X - J * H) / d + J * (H / d - maynardProfileIntegral ι)
      by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_nonneg (pow_nonneg hlog.le _), ← hscale, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hraw' (pow_nonneg hlog.le _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hmesh (abs_nonneg _)

/-- Specialize the uniform comparison to fixed affine data and a
fixed finite prime set. -/
public theorem maynard_diagonal_euler_integral {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W : ℕ) (hAB : ∀ i, (A i).Coprime (B i)) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (good : ℕ → Prop) [DecidablePred good]
    (hg :
      ∀ p,
        good p → 2 * Fintype.card ι < p ∧ W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) :
    ∃ K L : NNReal,
      ∀ N : ℕ,
        0 < N →
          (∀ p, p.Prime → p ≤ N + 1 → p ∈ P) →
            let R := N + 1
            let t := 1 / Real.log R
            let δ (p : ↥P) :=
              3 ^ Fintype.card ι * (1 + 2 * (Fintype.card ι : ℝ)) *
                (1 / (p.val : ℝ)) ^ (if good p.val then 2 else 1)
            let J :=
              ∏ p : ↥P,
                (1 + ∑ i, maynardEulerAlpha A B W p.val i) * (1 - (1 : ℝ) / p.val) ^ Fintype.card ι
            |(∑ r ∈ maynardAffineInput A B W R,
                      maynardLogSample R r ^ 2 /
                        (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ)) /
                    (Real.log R) ^ Fintype.card ι -
                  J * maynardProfileIntegral ι| ≤
              (K : ℝ) * t *
                  (Real.exp (∑ p, δ p) * ∑ p, (2 * Fintype.card ι * Real.log p.val) * δ p) *
                  (1 + t) ^ Fintype.card ι +
                |J| * (((1 + t) ^ Fintype.card ι - 1) + (L : ℝ) * t) := by
  obtain ⟨K, L, hK⟩ := maynard_diagonal_euler_integral_uniform (ι := ι)
  exact ⟨K, L, hK A B W hAB P hP good hg⟩

/-- Summing the local sieve weight over the absence and unit vectors gives
one plus the sum of the root coefficients. -/
private theorem seed_local_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ) :
    let u (i j : ι) : ℕ := if j = i then 1 else 0
    (∑ v ∈ insert 0 (Finset.univ.image u), squarefreeEulerWeight α v) = 1 + ∑ i, α i := by
  intro u
  have hzero (i : ι) : u i ≠ 0 := fun h ↦
    Nat.one_ne_zero ((ite_eq_left rfl).symm.trans (congrFun h i))
  have hinj : Function.Injective u := by
    intro i j h
    by_contra hne
    have he := congrFun h i
    simp only [u, ite_eq_left rfl, ite_eq_right hne] at he
    exact Nat.one_ne_zero he
  have hz : (0 : ι → ℕ) ∉ Finset.univ.image u := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact hzero i hi
  rw [Finset.sum_insert hz, Finset.sum_image hinj.injOn, squarefree_euler_weight_eq,
    ite_eq_left rfl]
  congr 1
  · rw [Finset.sum_eq_zero (fun i _ ↦ ite_eq_right (hzero i).symm)]
    exact add_zero 1
  · exact Finset.sum_congr rfl fun i _ ↦ squarefree_euler_weight_unit α i

/-- Bound a weighted reciprocal seed mass by independent prime choices.
The extra factor `β p` is charged only when the prime occupies a coordinate.
The nonnegativity hypothesis permits dropping the total-product cutoff. -/
public theorem maynard_weighted_seed_mass_le {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W R : ℕ)
    (hAB : ∀ i, (A i).Coprime (B i)) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hcover : ∀ p, p.Prime → p ≤ R → p ∈ P) (β : ℕ → ℝ) (hβ : ∀ p ∈ P, 0 ≤ β p) :
    (∑ r ∈ maynardAffineInput A B W R,
        (∏ p ∈ (∏ i, r i : ℕ).primeFactors, β p) /
          sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i)) ≤
      ∏ p ∈ P, (1 + ∑ i, β p * maynardEulerAlpha A B W p i) := by
  classical
  let S := maynardAffineInput A B W R
  let α := maynardEulerAlpha A B W
  let a (p : ℕ) (i : ι) := β p * α p i
  let ω := affineSieveRootCount Finset.univ A B
  let f (r : ι → ℕ) (p : ↥P) (i : ι) := (r i).factorization p.val
  let D := insert (0 : ι → ℕ) (Finset.univ.image fun (i : ι) j ↦ if j = i then 1 else 0)
  let w (v : ↥P → ι → ℕ) := ∏ p : ↥P, squarefreeEulerWeight (a p.val) (v p)
  have hb (r : ι → ℕ) (hr : r ∈ S) := Finset.mem_filter.mp hr
  have h0 (r : ι → ℕ) (hr : r ∈ S) (i : ι) : r i ≠ 0 :=
    Nat.ne_of_gt (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (hb r hr).1 i)).1
  have hP' (r : ι → ℕ) (hr : r ∈ S) : (∏ i, r i : ℕ).primeFactors ⊆ P := by
    intro p hp
    obtain ⟨hpp, hd, hn⟩ := Nat.mem_primeFactors.mp hp
    exact hcover p hpp ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans (hb r hr).2.2.1)
  have hzero (r : ι → ℕ) (hr : r ∈ S) {p : ℕ} (hp : p ∉ (∏ i, r i : ℕ).primeFactors) (i : ι) :
    (r i).factorization p = 0 :=
    Finsupp.notMem_support_iff.mp
      (fun hi ↦
        hp
          (Nat.primeFactors_mono (Finset.dvd_prod_of_mem r (Finset.mem_univ i))
            (hb r hr).2.1.ne_zero hi))
  have hf : Set.InjOn f (↑S : Set (ι → ℕ)) := by
    intro r hr s hs h
    funext i
    apply Nat.factorization_inj (h0 r hr i) (h0 s hs i)
    ext p
    by_cases hp : p ∈ P
    · exact congrFun (congrFun h ⟨p, hp⟩) i
    · exact
        (hzero r hr (fun h ↦ hp (hP' r hr h)) i).trans (hzero s hs (fun h ↦ hp (hP' s hs h)) i).symm
  have hnonzero (r : ι → ℕ) (hr : r ∈ S) (p : ↥P) (hp : p.val ∈ (∏ i, r i : ℕ).primeFactors) :
    f r p ≠ 0 := by
    intro hz
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨i, _, hi⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hd
    exact (hpp.factorization_pos_of_dvd (h0 r hr i) hi).ne' (congrFun hz i)
  have hsub : S.image f ⊆ Fintype.piFinset (fun _ : ↥P ↦ D) := by
    refine Finset.image_subset_iff.mpr fun r hr ↦ Fintype.mem_piFinset.mpr fun p ↦ ?_
    by_cases hp : p.val ∈ (∏ i, r i : ℕ).primeFactors
    · obtain ⟨i, he, _⟩ :=
        squarefree_euler_weight_support (α p.val) (v := f r p) (hnonzero r hr p hp)
          (by
            rw [maynard_euler_weight_on_input hr hp]
            refine one_div_ne_zero (sub_pos.mpr (Nat.cast_lt.mpr ?_)).ne'
            have hh :=
              affine_sieve_root_count_le Finset.univ A B (hP p p.property) (fun i _ ↦ hAB i)
            rw [Finset.card_univ] at hh
            exact
              hh.trans_lt
                ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt ((hb r hr).2.2.2.1 _ hp)))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩))
    · exact Finset.mem_insert.mpr (Or.inl (funext (hzero r hr hp)))
  have hw (v : ↥P → ι → ℕ) : 0 ≤ w v := by
    refine Finset.prod_nonneg fun p _ ↦ ?_
    rw [squarefree_euler_weight_eq]
    exact
      add_nonneg (ite_nonneg zero_le_one le_rfl)
        (Finset.sum_nonneg fun i _ ↦
          ite_nonneg
            (mul_nonneg (hβ p p.property)
              (maynard_euler_alpha_bounds A B W (hP p p.property) hAB i).1)
            le_rfl)
  change (∑ r ∈ S, (∏ p ∈ (∏ i, r i : ℕ).primeFactors, β p) / sieveLocalDenom ω (∏ i, r i)) ≤ _
  calc
    _ = ∑ v ∈ S.image f, w v := by
      rw [Finset.sum_image hf]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have he (p : ℕ) (hp : p ∈ P) :
        squarefreeEulerWeight (a p) (f r ⟨p, hp⟩) =
          (if p ∈ (∏ i, r i : ℕ).primeFactors then β p else 1) *
            squarefreeEulerWeight (α p) (f r ⟨p, hp⟩) := by
        by_cases h : p ∈ (∏ i, r i : ℕ).primeFactors
        · have hm := Fintype.mem_piFinset.mp (hsub (Finset.mem_image_of_mem f hr)) ⟨p, hp⟩
          have hn := hnonzero r hr ⟨p, hp⟩ h
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hm).resolve_left hn)
          rw [← hi, squarefree_euler_weight_unit, squarefree_euler_weight_unit, ite_eq_left h]
        · rw [ite_eq_right h, one_mul, euler_weight_eq_one_off (h0 r hr) h,
            euler_weight_eq_one_off (h0 r hr) h]
      have hc :
        w (f r) =
          (∏ p ∈ P, if p ∈ (∏ i, r i : ℕ).primeFactors then β p else 1) *
            ∏ p ∈ P, squarefreeEulerWeight (α p) (fun i ↦ (r i).factorization p) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort]
        exact Finset.prod_congr rfl fun p _ ↦ he p p.property
      rw [hc, Finset.prod_ite_mem, Finset.inter_eq_right.mpr (hP' r hr),
        maynard_euler_weight_eq_ite hAB (h0 r hr) (hb r hr).2.2.1 (hP' r hr), ite_eq_left hr,
        mul_one_div]
    _ ≤ ∑ v ∈ Fintype.piFinset (fun _ : ↥P ↦ D), w v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hw v
    _ = _ := by
      unfold w
      rw [← Finset.prod_univ_sum]
      calc
        _ = ∏ p : ↥P, (1 + ∑ i, a p.val i) :=
          Finset.prod_congr rfl fun p _ ↦ seed_local_mass (a p.val)
        _ = _ := Finset.prod_coe_sort P (fun p ↦ 1 + ∑ i, a p i)

/-- Bound the reciprocal seed mass by the Euler product of its local choices. -/
public theorem maynard_seed_mass_le_euler {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W R : ℕ)
    (hAB : ∀ i, (A i).Coprime (B i)) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hcover : ∀ p, p.Prime → p ≤ R → p ∈ P) :
    (∑ r ∈ maynardAffineInput A B W R,
        (1 : ℝ) / sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i)) ≤
      ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) := by
  simpa only [Finset.prod_const_one, one_mul] using
    maynard_weighted_seed_mass_le A B W R hAB P hP hcover (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)

end PseudoPrime.AnalyticNumberTheory.AGP
