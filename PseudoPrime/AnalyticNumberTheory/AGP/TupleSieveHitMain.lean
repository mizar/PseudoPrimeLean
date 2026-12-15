/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSievePrimeSubsets

/-! # Local expansion of the Maynard prime-hit main term -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- At a root of one primitive form, a second form vanishes precisely
when the two cross products are congruent modulo the same prime. -/
public theorem affine_hit_dvd_iff {a b c d t p : ℕ} (hp : p.Prime) (hab : a.Coprime b)
    (ht : p ∣ a * t + b) : p ∣ c * t + d ↔ a * d ≡ c * b [MOD p] := by
  have ha : ¬p ∣ a := hp.coprime_iff_not_dvd.mp (affine_root_coprime_slope hp hab ht)
  have hh : c * (a * t + b) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right ht c)
  have hh' : c * (a * t) + c * b ≡ 0 [MOD p] := by rwa [Nat.mul_add] at hh
  have he : a * (c * t + d) ≡ 0 [MOD p] ↔ a * d ≡ c * b [MOD p] := by
    have heq : a * (c * t + d) = c * (a * t) + a * d := by ring
    rw [heq]
    constructor
    · exact fun h ↦ (h.trans hh'.symm).add_left_cancel' (c * (a * t))
    · exact fun h ↦ (h.add_left (c * (a * t))).trans hh'
  rw [← he, Nat.modEq_zero_iff_dvd]
  exact ⟨fun h ↦ dvd_mul_of_dvd_right h a, fun h ↦ (hp.dvd_mul.mp h).resolve_left ha⟩

/-- The increase in the totient of an affine slope when adjoining a new
prime to its modulus. A prime in the slope costs `p`, all others
cost `p - 1`. -/
@[expose]
public def affinePrimeFactor (a p : ℕ) : ℕ :=
  if p ∣ a then p else p - 1

private theorem affine_prime_factor_pos {a p : ℕ} (hp : p.Prime) : 0 < affinePrimeFactor a p := by
  rw [affinePrimeFactor]
  split
  · exact hp.pos
  · exact Nat.sub_pos_of_lt hp.one_lt

/-- If the distinct primes in the new part do not divide the old
modulus, the totient ratio factors over precisely those primes. -/
private theorem affine_totient_factor_prod (a W : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hW : ∀ p ∈ P, ¬p ∣ W) :
    (a * (W * ∏ p ∈ P, p)).totient = (a * W).totient * ∏ p ∈ P, affinePrimeFactor a p := by
  classical
    induction P using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, mul_one]
  | @insert p P hmem ih =>
    have hpi := hp p (Finset.mem_insert_self _ _)
    have hWi := hW p (Finset.mem_insert_self _ _)
    have hP : ∀ q ∈ P, q.Prime := fun q hq ↦ hp q (Finset.mem_insert_of_mem hq)
    have hpP : ¬p ∣ ∏ q ∈ P, q := by
      intro h
      obtain ⟨q, hq, hd⟩ := (hpi.prime.dvd_finsetProd_iff _).mp h
      exact hmem ((Nat.prime_dvd_prime_iff_eq hpi (hP q hq)).mp hd ▸ hq)
    have he : p ∣ (a * (W * ∏ q ∈ P, q)) ↔ p ∣ a := by
      rw [hpi.dvd_mul, hpi.dvd_mul]
      simp only [hWi, hpP, or_false]
    rw [Finset.prod_insert hmem, Finset.prod_insert hmem,
      show a * (W * (p * ∏ q ∈ P, q)) = p * (a * (W * ∏ q ∈ P, q)) by ac_rfl]
    by_cases h : p ∣ a
    · rw [Nat.totient_mul_of_dvd (he.mpr h), affinePrimeFactor, ite_eq_left h,
        ih hP (fun q hq ↦ hW q (Finset.mem_insert_of_mem hq))]
      ac_rfl
    · rw [Nat.totient_mul_of_prime_of_not_dvd hpi (mt he.mp h), affinePrimeFactor, ite_eq_right h,
        ih hP (fun q hq ↦ hW q (Finset.mem_insert_of_mem hq))]
      ac_rfl

/-- Once the hit class is reduced, the main term splits into its initial
class density and a reciprocal factor at each selected prime. -/
private theorem affine_prime_main_factor (a b W : ℕ) (T P : Finset ℕ) (t : ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hW : ∀ p ∈ P, ¬p ∣ W) (ht : (a * t + b).Coprime (W * ∏ p ∈ P, p)) :
    affinePrimeMain a b T (W * ∏ p ∈ P, p) t =
      ((a.totient : ℝ) / ((a * W).totient : ℝ) * T.card) *
        ∏ p ∈ P, 1 / (affinePrimeFactor a p : ℝ) := by
  rw [affinePrimeMain, ite_eq_left ht, affine_totient_factor_prod a W P hp hW, Nat.cast_mul,
    Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- A selected coordinate can accompany a prime hit exactly when their
roots do not coincide at the selected prime. The tested coordinate
itself never passes this condition. -/
@[expose]
public def primeHitAllowed {ι : Type*} (A B : ι → ℕ) (m : ι) (p : ℕ) (i : ι) : Prop :=
  ¬A i * B m ≡ A m * B i [MOD p]

/-- Decide whether the two roots can coexist with a prime hit. -/
public instance primeHitAllowedDecidable {ι : Type*} (A B : ι → ℕ) (m : ι) (p : ℕ) (i : ι) :
    Decidable (primeHitAllowed A B m p i) :=
  inferInstanceAs (Decidable (¬A i * B m ≡ A m * B i [MOD p]))

/-- A prime in the product of a squarefree tuple belongs to one of
its coordinate supports. -/
private theorem hit_support_coord {ι : Type*} [Fintype ι] {r : ι → ℕ} (hr : Squarefree (∏ i, r i))
    {p : ℕ} (hp : p ∈ (∏ i, r i).primeFactors) : ∃ i, p ∈ (r i).primeFactors := by
  obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨i, _, hi⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hd
  exact
    ⟨i,
      Nat.mem_primeFactors.mpr
        ⟨hpp, hi, Finset.prod_ne_zero_iff.mp hr.ne_zero i (Finset.mem_univ i)⟩⟩

/-- At a compatible class, divisibility constraints select roots at the
primes in its new part. The hit is reduced if and only if all selected
roots avoid the hit form. -/
private theorem affine_selected_hit_reduced {ι : Type*} [Fintype ι] {A B r s : ι → ℕ}
    (hAB : ∀ i, (A i).Coprime (B i)) (m : ι) (hr : Squarefree (∏ i, r i))
    (hs : Squarefree (∏ i, s i)) {Q U : Finset ℕ} (hQ : Q ⊆ (∏ i, r i).primeFactors)
    (hU : U ⊆ (∏ i, s i).primeFactors) {W t : ℕ} (hW : (A m * t + B m).Coprime W)
    (htr : ∀ i, primeDivisorTuple r Q i ∣ A i * t + B i)
    (hts : ∀ i, primeDivisorTuple s U i ∣ A i * t + B i) :
    (A m * t + B m).Coprime (W * ∏ p ∈ Q ∪ U, p) ↔
      (∀ p ∈ Q, ∀ i, p ∈ (r i).primeFactors → primeHitAllowed A B m p i) ∧
        (∀ p ∈ U, ∀ i, p ∈ (s i).primeFactors → primeHitAllowed A B m p i) := by
  classical
  rw [Nat.coprime_mul_iff_right, and_iff_right hW, Nat.coprime_prod_right_iff]
  have aux (x : ι → ℕ) (V : Finset ℕ) (hx : ∀ i, primeDivisorTuple x V i ∣ A i * t + B i) (p : ℕ)
    (hp : p ∈ V) (i : ι) (hi : p ∈ (x i).primeFactors) :
    (A m * t + B m).Coprime p ↔ primeHitAllowed A B m p i := by
    have hpi := (Nat.mem_primeFactors.mp hi).1
    have hdiv : p ∣ primeDivisorTuple x V i := by
      exact
        Nat.dvd_of_mem_primeFactors
          (by
            rw [prime_divisor_tuple_factors]
            exact Finset.mem_inter.mpr ⟨hp, hi⟩)
    rw [Nat.coprime_comm, hpi.coprime_iff_not_dvd, primeHitAllowed,
      affine_hit_dvd_iff hpi (hAB i) (hdiv.trans (hx i))]
  constructor
  · intro h
    exact
      ⟨fun p hp i hi ↦ (aux r Q htr p hp i hi).mp (h p (Finset.mem_union_left _ hp)),
        fun p hp i hi ↦ (aux s U hts p hp i hi).mp (h p (Finset.mem_union_right _ hp))⟩
  · intro ⟨hQ', hU'⟩ p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨i, hi⟩ := hit_support_coord hr (hQ h)
      exact (aux r Q htr p h i hi).mpr (hQ' p h i hi)
    · obtain ⟨i, hi⟩ := hit_support_coord hs (hU h)
      exact (aux s U hts p h i hi).mpr (hU' p h i hi)

/-- The one-prime hit kernel uses the totient factor for the hit slope.
It is zero if a selected root forces the hit to vanish or the two
divisor choices conflict. The empty choice has weight one. -/
@[expose]
public noncomputable def maynardHitLocalPair {ι : Type*} (A B : ι → ℕ) (m : ι) (p : ℕ)
    (d e : Option ι) : ℝ := by
  classical
  let g := (affinePrimeFactor (A m) p : ℝ)
  exact
    match d, e with
    | none, none => 1
    | some i, none | none, some i => if primeHitAllowed A B m p i then -(p : ℝ) / g else 0
    | some i, some j => if i = j ∧ primeHitAllowed A B m p i then (p : ℝ) ^ 2 / g else 0

/-- A selected prime carries the coordinate it has in the original tuple. -/
private theorem kept_coordinate_of_mem {ι : Type*} [Fintype ι] {r : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) {Q : Finset ℕ} {p : ℕ} (hp : p ∈ Q) {i : ι}
    (hi : p ∈ (r i).primeFactors) : keptPrimeCoordinate r Q p = some i := by
  rw [keptPrimeCoordinate, ite_eq_left hp, tuple_prime_coordinate_eq hr hi]

/-- If either selected divisor contains a prime at a root of the hit form,
then the local product vanishes. This is independent of the other divisor. -/
private theorem hit_factor_zero_of_collision {ι : Type*} (A B : ι → ℕ) (m : ι) (p : ℕ) (i : ι)
    (e : Option ι) (h : ¬primeHitAllowed A B m p i) :
    maynardHitLocalPair A B m p (some i) e = 0 ∧ maynardHitLocalPair A B m p e (some i) = 0 := by
  classical
    cases e with
  | none => simp only [maynardHitLocalPair, ite_eq_right h, and_self]
  | some j =>
    have h1 : ¬(i = j ∧ primeHitAllowed A B m p i) := fun h' ↦ h h'.2
    have h2 : ¬(j = i ∧ primeHitAllowed A B m p j) := fun h' ↦ h (h'.1 ▸ h'.2)
    simp only [maynardHitLocalPair, ite_eq_right h1, ite_eq_right h2, and_self]

/-- The product of local hit factors is the signed arithmetic kernel when
the selections are compatible and the class is reduced. -/
private theorem hit_selected_prod_eq {ι : Type*} [Fintype ι] (A B r s : ι → ℕ) (m : ι)
    (hr : Squarefree (∏ i, r i)) (hs : Squarefree (∏ i, s i)) {Q U P : Finset ℕ}
    (hQ : Q ⊆ (∏ i, r i).primeFactors) (hU : U ⊆ (∏ i, s i).primeFactors) (hP : Q ∪ U ⊆ P)
    (hc : ∀ p ∈ Q ∩ U, ∀ i j, p ∈ (r i).primeFactors → p ∈ (s j).primeFactors → i = j)
    (hx : ∀ p ∈ Q, ∀ i, p ∈ (r i).primeFactors → primeHitAllowed A B m p i)
    (hy : ∀ p ∈ U, ∀ i, p ∈ (s i).primeFactors → primeHitAllowed A B m p i) :
    (∏ p ∈ Q ∪ U,
        if p ∈ Q ∧ p ∈ U then (p : ℝ) ^ 2 / affinePrimeFactor (A m) p
        else -(p : ℝ) / affinePrimeFactor (A m) p) =
      ∏ p : ↥P,
        maynardHitLocalPair A B m p.val (keptPrimeCoordinate r Q p.val)
          (keptPrimeCoordinate s U p.val) := by
  classical
  let f (p : ℕ) :=
    maynardHitLocalPair A B m p (keptPrimeCoordinate r Q p) (keptPrimeCoordinate s U p)
  rw [Finset.prod_coe_sort P f]
  refine (Finset.prod_congr rfl (fun p hp ↦ ?_)).trans (Finset.prod_subset hP fun p _ hp ↦ ?_)
  · dsimp only [f]
    by_cases hq : p ∈ Q
    · obtain ⟨i, hi⟩ := hit_support_coord hr (hQ hq)
      rw [kept_coordinate_of_mem hr hq hi]
      by_cases hu : p ∈ U
      · obtain ⟨j, hj⟩ := hit_support_coord hs (hU hu)
        have hij := hc p (Finset.mem_inter.mpr ⟨hq, hu⟩) i j hi hj
        rw [kept_coordinate_of_mem hs hu hj, ← hij]
        simp only [hq, hu, and_self, true_and, ite_true, maynardHitLocalPair,
          ite_eq_left (hx p hq i hi)]
      · rw [keptPrimeCoordinate, ite_eq_right hu, ite_eq_right (fun h ↦ hu h.2),
          maynardHitLocalPair, ite_eq_left (hx p hq i hi)]
    · have hu := (Finset.mem_union.mp hp).resolve_left hq
      obtain ⟨j, hj⟩ := hit_support_coord hs (hU hu)
      rw [keptPrimeCoordinate, ite_eq_right hq, kept_coordinate_of_mem hs hu hj,
        ite_eq_right (fun h ↦ hq h.1), maynardHitLocalPair, ite_eq_left (hy p hu j hj)]
  · change f p = 1
    dsimp only [f]
    rw [keptPrimeCoordinate, ite_eq_right (fun h ↦ hp (Finset.mem_union_left _ h)),
      keptPrimeCoordinate, ite_eq_right (fun h ↦ hp (Finset.mem_union_right _ h))]
    rfl

/-- The signed contributions of a pair of selected prime sets split
into the one-prime numerator over the affine totient factor. -/
private theorem hit_selected_signed_prod (a : ℕ) (Q U : Finset ℕ) (C : ℝ) :
    (∏ p ∈ Q, -(p : ℝ)) * (∏ p ∈ U, -(p : ℝ)) * (C * ∏ p ∈ Q ∪ U, 1 / (affinePrimeFactor a p : ℝ)) =
      C *
        ∏ p ∈ Q ∪ U,
          if p ∈ Q ∧ p ∈ U then (p : ℝ) ^ 2 / affinePrimeFactor a p
          else -(p : ℝ) / affinePrimeFactor a p := by
  have h (T : Finset ℕ) (hT : T ⊆ Q ∪ U) :
    (∏ p ∈ Q ∪ U, if p ∈ T then -(p : ℝ) else 1) = ∏ p ∈ T, -(p : ℝ) := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hT]
  rw [← h Q Finset.subset_union_left, ← h U Finset.subset_union_right]
  calc
    _ =
        C *
          ∏ p ∈ Q ∪ U,
            (if p ∈ Q then -(p : ℝ) else 1) * (if p ∈ U then -(p : ℝ) else 1) *
              (1 / (affinePrimeFactor a p : ℝ)) :=
      by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ac_rfl
    _ = _ := by
      refine congrArg (C * ·) (Finset.prod_congr rfl fun p hp ↦ ?_)
      by_cases hq : p ∈ Q
      · by_cases hu : p ∈ U
        · simp only [hq, hu, and_self, ite_true, neg_mul_neg, mul_one_div, pow_two]
        · simp only [hq, hu, and_false, ite_true, ite_false, mul_one, mul_one_div]
      · have hu := (Finset.mem_union.mp hp).resolve_left hq
        simp only [hq, hu, false_and, ite_true, ite_false, one_mul, mul_one_div]

/-- On a supported divisor pair, the prime-hit class main term,
including the Möbius numerators, factors over the selected primes.
The factorization includes incompatible and nonreduced classes. -/
private theorem prime_subset_hit_main {ι : Type*} [Fintype ι] {A B r s : ι → ℕ}
    (hAB : ∀ i, (A i).Coprime (B i)) (m : ι) (hr : Squarefree (∏ i, r i))
    (hs : Squarefree (∏ i, s i)) {Q U P : Finset ℕ} (hQ : Q ⊆ (∏ i, r i).primeFactors)
    (hU : U ⊆ (∏ i, s i).primeFactors) (hP : Q ∪ U ⊆ P) {W R v : ℕ} (T : Finset ℕ)
    (hv : (A m * v + B m).Coprime W)
    (hd : primeDivisorTuple r Q ∈ maynardDivisorTuples (maynardAffineInput A B W R) R)
    (he : primeDivisorTuple s U ∈ maynardDivisorTuples (maynardAffineInput A B W R) R) :
    let d := primeDivisorTuple r Q
    let e := primeDivisorTuple s U
    (∏ p ∈ Q, -(p : ℝ)) * (∏ p ∈ U, -(p : ℝ)) *
        ((tuplePairRoot Finset.univ A B d e W v).elim 0
          (affinePrimeMain (A m) (B m) T (tuplePairModulus Finset.univ W d e))) =
      (((A m).totient : ℝ) / (((A m) * W).totient : ℝ) * T.card) *
        ∏ p : ↥P,
          maynardHitLocalPair A B m p.val (keptPrimeCoordinate r Q p.val)
            (keptPrimeCoordinate s U p.val) := by
  intro d e
  classical
  obtain ⟨_, hdr, hds⟩ := maynard_affine_divisor_spec hd
  obtain ⟨_, her, hes⟩ := maynard_affine_divisor_spec he
  let χ := Set.Pairwise (↑(Finset.univ : Finset ι)) (Nat.Coprime.onFun fun i ↦ Nat.lcm (d i) (e i))
  let f (p : ↥P) :=
    maynardHitLocalPair A B m p.val (keptPrimeCoordinate r Q p.val) (keptPrimeCoordinate s U p.val)
  have hblank {p : ℕ} (hp : p ∈ Q ∪ U) (hz : f ⟨p, hP hp⟩ = 0) : ∏ p, f p = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨p, hP hp⟩) hz
  by_cases hc : χ
  · have ht :=
      tuple_pair_root_exists Finset.univ A B d e (v := v) (W := W)
        (fun i _ ↦ Nat.pos_of_ne_zero (hds i).1.ne_zero)
        (fun i _ ↦ Nat.pos_of_ne_zero (hes i).1.ne_zero)
        (fun i _ ↦ ⟨(hds i).2.2.symm, (hes i).2.2.symm⟩) (fun i _ ↦ ⟨(hds i).2.1, (hes i).2.1⟩) hc
    let t := ht.choose
    have hW (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) : W.Coprime (Nat.lcm (d i) (e i)) :=
      ((hds i).2.1.mul_right (hes i).2.1).of_dvd_right
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have hprod := prime_divisor_pair_lcm_prod hr hs hQ hU hc
    have hmod : tuplePairModulus Finset.univ W d e = W * ∏ p ∈ Q ∪ U, p :=
      (tuple_pair_modulus_of_roots hdr her ht.choose_spec.2.1 ht.choose_spec.2.2 hW).trans
        (congrArg (W * ·) hprod)
    have hp (p : ℕ) (hp : p ∈ Q ∪ U) : p.Prime :=
      (Finset.mem_union.mp hp).elim (fun h ↦ (Nat.mem_primeFactors.mp (hQ h)).1)
        (fun h ↦ (Nat.mem_primeFactors.mp (hU h)).1)
    have hnp (p : ℕ) (hm : p ∈ Q ∪ U) : ¬p ∣ W := by
      have hw : W.Coprime (∏ i, Nat.lcm (d i) (e i)) := Nat.coprime_prod_right_iff.mpr hW
      rw [hprod] at hw
      exact (hp p hm).coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mp hw p hm).symm
    have hvt : (A m * t + B m).Coprime W := by
      rw [Nat.coprime_iff_gcd_eq_one, ((ht.choose_spec.1.mul_left (A m)).add_right (B m)).gcd_eq]
      exact hv
    have hreduced :=
      affine_selected_hit_reduced hAB m hr hs hQ hU hvt
        (fun i ↦ ht.choose_spec.2.1 i (Finset.mem_univ i))
        (fun i ↦ ht.choose_spec.2.2 i (Finset.mem_univ i))
    rw [tuplePairRoot, dite_eq_left ht, Option.elim_some, hmod]
    by_cases hred : (A m * t + B m).Coprime (W * ∏ p ∈ Q ∪ U, p)
    · rw [affine_prime_main_factor _ _ _ _ _ _ hp hnp hred, hit_selected_signed_prod]
      obtain ⟨hx, hy⟩ := hreduced.mp hred
      rw [hit_selected_prod_eq A B r s m hr hs hQ hU hP
          ((prime_divisor_pair_compat_iff hr hs Q U).mp hc) hx hy]
    · rw [affinePrimeMain, ite_eq_right hred, mul_zero]
      have hh := mt hreduced.mpr hred
      simp only [not_and_or] at hh
      rcases hh with hx | hy
      · simp only [not_forall] at hx
        obtain ⟨p, hq, i, hi, hz⟩ := hx
        have hmem := Finset.mem_union_left U hq
        have hzero : f ⟨p, hP hmem⟩ = 0 := by
          change maynardHitLocalPair A B m p (keptPrimeCoordinate r Q p) _ = 0
          rw [kept_coordinate_of_mem hr hq hi]
          exact (hit_factor_zero_of_collision _ _ _ _ _ _ hz).1
        rw [show (∏ p, f p) = 0 from hblank hmem hzero, mul_zero]
      · simp only [not_forall] at hy
        obtain ⟨p, hu, i, hi, hz⟩ := hy
        have hmem := Finset.mem_union_right Q hu
        have hzero : f ⟨p, hP hmem⟩ = 0 := by
          change maynardHitLocalPair A B m p _ (keptPrimeCoordinate s U p) = 0
          rw [kept_coordinate_of_mem hs hu hi]
          exact (hit_factor_zero_of_collision _ _ _ _ _ _ hz).2
        rw [show (∏ p, f p) = 0 from hblank hmem hzero, mul_zero]
  · have ht :
      ¬∃ t : ℕ,
          t ≡ v [MOD W] ∧
            (∀ i ∈ (Finset.univ : Finset ι), d i ∣ A i * t + B i) ∧
            (∀ i ∈ (Finset.univ : Finset ι), e i ∣ A i * t + B i) :=
      fun ⟨_, _, htr, hts⟩ ↦ hc (tuple_lcms_pairwise hdr her htr hts)
    rw [tuplePairRoot, dite_eq_right ht, Option.elim_none, mul_zero]
    have hconf := mt (prime_divisor_pair_compat_iff hr hs Q U).mpr hc
    simp only [not_forall] at hconf
    obtain ⟨p, hp, i, j, hi, hj, hij⟩ := hconf
    obtain ⟨hq, hu⟩ := Finset.mem_inter.mp hp
    have hmem := Finset.mem_union_left U hq
    have hzero : f ⟨p, hP hmem⟩ = 0 := by
      change maynardHitLocalPair A B m p (keptPrimeCoordinate r Q p) (keptPrimeCoordinate s U p) = 0
      rw [kept_coordinate_of_mem hr hq hi, kept_coordinate_of_mem hs hu hj, maynardHitLocalPair,
        ite_eq_right (fun hh ↦ hij hh.1)]
    rw [show (∏ p, f p) = 0 from hblank hmem hzero, mul_zero]

/-- The affine profile inputs are squarefree and satisfy the product cutoff. -/
public theorem hit_input_support {ι : Type*} [Fintype ι] {A B r : ι → ℕ} {W R : ℕ}
    (hr : r ∈ maynardAffineInput A B W R) : Squarefree (∏ i, r i) ∧ (∏ i, r i) ≤ R := by
  classical
  obtain ⟨_, hs, hR, _⟩ := Finset.mem_filter.mp hr
  exact ⟨hs, hR⟩

/-- After expanding the Maynard coefficients, the prime-hit main term is
a double sum over profile inputs with a product of local hit kernels.
The summed kernels account for every divisor choice, including all
choices incompatible with a prime value. -/
public theorem maynard_hit_main_euler_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W v R : ℕ) (m : ι) (T : Finset ℕ) (hAB : ∀ i, (A i).Coprime (B i))
    (hv : (A m * v + B m).Coprime W) :
    let S := maynardAffineInput A B W R
    let D := maynardDivisorTuples S R
    let coeff := maynardAffineCoeff A B W R
    let y (r : ι → ℕ) := maynardProfile (fun i ↦ Real.log (r i) / Real.log R)
    let ω := affineSieveRootCount Finset.univ A B
    let C := ((A m).totient : ℝ) / (((A m) * W).totient : ℝ) * T.card
    (∑ d ∈ D,
        ∑ e ∈ D,
          coeff d * coeff e *
            ((tuplePairRoot Finset.univ A B d e W v).elim 0
              (affinePrimeMain (A m) (B m) T (tuplePairModulus Finset.univ W d e)))) =
      ∑ r ∈ S,
        (y r / sieveLocalDenom ω (∏ i, r i)) *
          ∑ s ∈ S,
            (y s / sieveLocalDenom ω (∏ i, s i)) *
              (C *
                ∏ p ∈ (∏ i, r i).primeFactors ∪ (∏ i, s i).primeFactors,
                  ∑ d ∈ ({none, tuplePrimeCoordinate r p} : Finset (Option ι)),
                    ∑ e ∈ ({none, tuplePrimeCoordinate s p} : Finset (Option ι)),
                      maynardHitLocalPair A B m p d e) := by
  intro S D coeff y ω C
  classical
  let K (d e : ι → ℕ) :=
    (tuplePairRoot Finset.univ A B d e W v).elim 0
      (affinePrimeMain (A m) (B m) T (tuplePairModulus Finset.univ W d e))
  have hs (r : ι → ℕ) (hr : r ∈ S) : Squarefree (∏ i, r i) ∧ (∏ i, r i) ≤ R := hit_input_support hr
  have hd (r : ι → ℕ) (hr : r ∈ S) (d : ι → ℕ) (h : ∀ i, d i ∣ r i) : d ∈ D :=
    (mem_maynard_divisor_tuples (fun s hs' ↦ Nat.pos_of_ne_zero (hs s hs').1.ne_zero)
          (fun s hs' ↦ (hs s hs').2)).mpr
      ⟨r, hr, h⟩
  change (∑ d ∈ D, ∑ e ∈ D, maynardTupleCoeff S ω y d * maynardTupleCoeff S ω y e * K d e) = _
  rw [sum_maynard_coeff_prime_subsets D S ω y K (fun r hr ↦ (hs r hr).1) hd]
  refine
    Finset.sum_congr rfl fun r hr ↦
      congrArg (fun x ↦ y r / sieveLocalDenom ω (∏ i, r i) * x)
        (Finset.sum_congr rfl fun s hs' ↦
          congrArg (fun x ↦ y s / sieveLocalDenom ω (∏ i, s i) * x) ?_)
  let P := (∏ i, r i).primeFactors ∪ (∏ i, s i).primeFactors
  let F (p : ↥P) (d e : Option ι) := maynardHitLocalPair A B m p.val d e
  let Dr (p : ↥P) : Finset (Option ι) := {none, tuplePrimeCoordinate r p.val}
  let Ds (p : ↥P) : Finset (Option ι) := {none, tuplePrimeCoordinate s p.val}
  have hcase (Q U : Finset ℕ) (hQ : Q ∈ (∏ i, r i).primeFactors.powerset)
    (hU : U ∈ (∏ i, s i).primeFactors.powerset) :
    (∏ p ∈ Q, -(p : ℝ)) * (∏ p ∈ U, -(p : ℝ)) * K (primeDivisorTuple r Q) (primeDivisorTuple s U) =
      C * ∏ p, F p (keptPrimeCoordinate r Q p.val) (keptPrimeCoordinate s U p.val) :=
    prime_subset_hit_main hAB m (hs r hr).1 (hs s hs').1 (Finset.mem_powerset.mp hQ)
      (Finset.mem_powerset.mp hU)
      (Finset.union_subset ((Finset.mem_powerset.mp hQ).trans Finset.subset_union_left)
        ((Finset.mem_powerset.mp hU).trans Finset.subset_union_right))
      T hv (hd r hr _ (prime_divisor_tuple_dvd r Q)) (hd s hs' _ (prime_divisor_tuple_dvd s U))
  change
    _ =
      C *
        ∏ p ∈ P,
          ∑ d ∈ ({none, tuplePrimeCoordinate r p} : Finset (Option ι)),
            ∑ e ∈ ({none, tuplePrimeCoordinate s p} : Finset (Option ι)),
              maynardHitLocalPair A B m p d e
  have hcast :=
    Finset.prod_coe_sort P
      (fun p : ℕ ↦
        ∑ d ∈ ({none, tuplePrimeCoordinate r p} : Finset (Option ι)),
          ∑ e ∈ ({none, tuplePrimeCoordinate s p} : Finset (Option ι)),
            maynardHitLocalPair A B m p d e)
  rw [← hcast]
  calc
    _ =
        C *
          ∑ Q ∈ (∏ i, r i).primeFactors.powerset,
            ∑ U ∈ (∏ i, s i).primeFactors.powerset,
              ∏ p, F p (keptPrimeCoordinate r Q p.val) (keptPrimeCoordinate s U p.val) :=
      by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Q hQ ↦ Finset.sum_congr rfl fun U hU ↦ hcase Q U hQ hU
    _ = C * ∑ d ∈ Fintype.piFinset Dr, ∑ e ∈ Fintype.piFinset Ds, ∏ p, F p (d p) (e p) := by
      refine congrArg (C * ·) ?_
      rw [← sum_prime_coordinate_choices (P := P) (hs r hr).1 Finset.subset_union_left]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      exact
        sum_prime_coordinate_choices (P := P) (hs s hs').1 Finset.subset_union_right
          (fun e ↦ ∏ p, F p (keptPrimeCoordinate r Q p.val) (e p))
    _ = _ := by
      refine congrArg (C * ·) ?_
      have hfold (d : ↥P → Option ι) :
        (∑ e ∈ Fintype.piFinset Ds, ∏ p, F p (d p) (e p)) = ∏ p, ∑ e ∈ Ds p, F p (d p) e :=
        (Finset.prod_univ_sum Ds (fun p e ↦ F p (d p) e)).symm
      simp only [hfold]
      exact (Finset.prod_univ_sum Dr (fun p d ↦ ∑ e ∈ Ds p, F p d e)).symm

/-- Delete a coordinate when its root would force the hit form to have
the same prime divisor. This encodes the allowed prime assignments. -/
@[expose]
public noncomputable def primeHitCoordinate {ι : Type*} (A B : ι → ℕ) (m : ι) (p : ℕ) :
    Option ι → Option ι
  | none => none
  | some i => if primeHitAllowed A B m p i then some i else none

/-- Evaluate the local sum after removing the forbidden coordinates.
In particular a prime kept in only one permitted support has weight
`1-p/g` with `g` the affine totient factor. -/
public theorem maynard_hit_local_sum {ι : Type*} [DecidableEq ι] (A B : ι → ℕ) (m : ι) (p : ℕ)
    (u v : Option ι) :
    let g := (affinePrimeFactor (A m) p : ℝ)
    (∑ d ∈ ({none, u} : Finset (Option ι)),
        ∑ e ∈ ({none, v} : Finset (Option ι)), maynardHitLocalPair A B m p d e) =
      match primeHitCoordinate A B m p u, primeHitCoordinate A B m p v with
      | none, none => 1
      | some _, none | none, some _ => 1 - (p : ℝ) / g
      | some i, some j => 1 - 2 * ((p : ℝ) / g) + if i = j then (p : ℝ) ^ 2 / g else 0 := by
  intro g
  dsimp only [g]
  have h0 : ({none, none} : Finset (Option ι)) = {none} :=
    Finset.insert_eq_of_mem (Finset.mem_singleton_self _)
  have hn (i : ι) : (none : Option ι) ∉ ({some i} : Finset (Option ι)) := fun h ↦
    Option.some_ne_none _ (Finset.mem_singleton.mp h).symm
  cases u with
  | none =>
    cases v with
    | none => simp only [h0, Finset.sum_singleton, primeHitCoordinate, maynardHitLocalPair]
    | some j =>
      by_cases hj : primeHitAllowed A B m p j
      · simp only [h0, Finset.sum_singleton, Finset.sum_insert (hn j), primeHitCoordinate,
          maynardHitLocalPair, ite_eq_left hj, neg_div, sub_eq_add_neg]
      · simp only [h0, Finset.sum_singleton, Finset.sum_insert (hn j), primeHitCoordinate,
          maynardHitLocalPair, ite_eq_right hj, add_zero]
  | some i =>
    cases v with
    | none =>
      by_cases hi : primeHitAllowed A B m p i
      · simp only [h0, Finset.sum_singleton, Finset.sum_insert (hn i), primeHitCoordinate,
          maynardHitLocalPair, ite_eq_left hi, neg_div, sub_eq_add_neg]
      · simp only [h0, Finset.sum_singleton, Finset.sum_insert (hn i), primeHitCoordinate,
          maynardHitLocalPair, ite_eq_right hi, add_zero]
    | some
      j =>
      by_cases hi : primeHitAllowed A B m p i <;> by_cases hj : primeHitAllowed A B m p j
      · simp only [Finset.sum_insert (hn i), Finset.sum_insert (hn j), Finset.sum_singleton,
          primeHitCoordinate, maynardHitLocalPair, hi, hj, ite_true, and_true, neg_div]
        ring
      · have hij : ¬(i = j ∧ primeHitAllowed A B m p i) := fun h ↦ hj (h.1 ▸ h.2)
        simp only [Finset.sum_insert (hn i), Finset.sum_insert (hn j), Finset.sum_singleton,
          primeHitCoordinate, maynardHitLocalPair, ite_eq_left hi, ite_eq_right hj,
          ite_eq_right hij, add_zero, neg_div, sub_eq_add_neg]
      · have hij : ¬(i = j ∧ primeHitAllowed A B m p i) := fun h ↦ hi h.2
        simp only [Finset.sum_insert (hn i), Finset.sum_insert (hn j), Finset.sum_singleton,
          primeHitCoordinate, maynardHitLocalPair, ite_eq_right hi, ite_eq_left hj,
          ite_eq_right hij, add_zero, neg_div, sub_eq_add_neg]
      · have hij : ¬(i = j ∧ primeHitAllowed A B m p i) := fun h ↦ hi h.2
        simp only [Finset.sum_insert (hn i), Finset.sum_insert (hn j), Finset.sum_singleton,
          primeHitCoordinate, maynardHitLocalPair, ite_eq_right hi, ite_eq_right hj,
          ite_eq_right hij, add_zero]

/-- The local hit sum separates into an omitted-prime term and the
rescaled common-prime term. The latter gives the signed kernel with
the totient factor in place of the prime. This is the local identity
for changing to the hit-specific profile coefficients. -/
public theorem maynard_hit_local_rescale {ι : Type*} [DecidableEq ι] (A B : ι → ℕ) (m : ι) {p : ℕ}
    (hp : p.Prime) (u v : Option ι) :
    let g := (affinePrimeFactor (A m) p : ℝ)
    let q := (p : ℝ) / g
    let a := primeHitCoordinate A B m p u
    let b := primeHitCoordinate A B m p v
    let omitted (x : Option ι) :=
      match x with
      | none => (1 : ℝ)
      | some _ => 1 - q
    (∑ d ∈ ({none, u} : Finset (Option ι)),
        ∑ e ∈ ({none, v} : Finset (Option ι)), maynardHitLocalPair A B m p d e) =
      omitted a * omitted b +
        match a, b with
        | some i, some j => q ^ 2 * (if i = j then g - 1 else -1)
        | _, _ => 0 := by
  intro g q a b omitted
  rw [maynard_hit_local_sum]
  change
    (match a, b with
      | none, none => 1
      | some _, none | none, some _ => 1 - q
      | some i, some j => 1 - 2 * q + if i = j then (p : ℝ) ^ 2 / g else 0) =
      _
  have hg : g ≠ 0 := Nat.cast_ne_zero.mpr (affine_prime_factor_pos hp).ne'
  generalize a = i
  generalize b = j
  cases i with
  | none => cases j <;> simp only [omitted, one_mul, add_zero]
  | some i =>
    cases j with
    | none => simp only [omitted, mul_one, add_zero]
    | some j =>
      dsimp only [omitted]
      by_cases hij : i = j
      · simp only [ite_eq_left hij]
        have hh : (p : ℝ) ^ 2 / g = q ^ 2 * g := by
          dsimp only [q]
          rw [div_pow, sq g, ← div_div, div_mul_cancel₀ _ hg]
        rw [hh]
        ring
      · simp only [ite_eq_right hij]
        ring

/-- The retained part of a prime after the hit-specific change of
coefficients. A missing coordinate contributes zero. -/
@[expose]
public noncomputable def maynardHitRetained (a p : ℕ) {ι : Type*} : Option ι → ℝ
  | none => 0
  | some _ => (p : ℝ) / affinePrimeFactor a p

/-- The unretained part of a prime after the hit-specific change of
coefficients. A missing coordinate contributes one. -/
@[expose]
public noncomputable def maynardHitOmitted (a p : ℕ) {ι : Type*} : Option ι → ℝ
  | none => 1
  | some _ => 1 - (p : ℝ) / affinePrimeFactor a p

/-- The common retained prime contributes the signed pair factor
formed with the affine totient factor. -/
@[expose]
public noncomputable def maynardHitCommonPair {ι : Type*} [DecidableEq ι] (a p : ℕ)
    (d e : Option ι) : ℝ :=
  match d, e with
  | some i, some j => if i = j then (affinePrimeFactor a p : ℝ) - 1 else -1
  | _, _ => 0

/-- Weights for moving each input tuple onto a specified retained
prime set. The missing choices vanish at retained primes and only
unretained permitted primes contribute correction factors. -/
@[expose]
public noncomputable def maynardHitSeedWeight {ι : Type*} (A B : ι → ℕ) (m : ι) (P V : Finset ℕ)
    (r : ι → ℕ) : ℝ :=
  (∏ p ∈ V, maynardHitRetained (A m) p (primeHitCoordinate A B m p (tuplePrimeCoordinate r p))) *
    ∏ p ∈ P \ V, maynardHitOmitted (A m) p (primeHitCoordinate A B m p (tuplePrimeCoordinate r p))

/-- Expanding the product of rescaled local sums leaves a sum indexed
by the common retained primes. The terms attached to all other primes
separate into one weight on each input. -/
private theorem maynard_hit_common_subsets {ι : Type*} [DecidableEq ι] (A B r s : ι → ℕ) (m : ι)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P,
        ∑ d ∈ ({none, tuplePrimeCoordinate r p} : Finset (Option ι)),
          ∑ e ∈ ({none, tuplePrimeCoordinate s p} : Finset (Option ι)),
            maynardHitLocalPair A B m p d e) =
      ∑ V ∈ P.powerset,
        maynardHitSeedWeight A B m P V r * maynardHitSeedWeight A B m P V s *
          ∏ p ∈ V,
            maynardHitCommonPair (A m) p (primeHitCoordinate A B m p (tuplePrimeCoordinate r p))
              (primeHitCoordinate A B m p (tuplePrimeCoordinate s p)) := by
  let act (t : ι → ℕ) (p : ℕ) := primeHitCoordinate A B m p (tuplePrimeCoordinate t p)
  let keep (t : ι → ℕ) (p : ℕ) := maynardHitRetained (A m) p (act t p)
  let dropCoeff (t : ι → ℕ) (p : ℕ) := maynardHitOmitted (A m) p (act t p)
  let K (p : ℕ) := maynardHitCommonPair (A m) p (act r p) (act s p)
  have hloc (p : ℕ) (hp : p ∈ P) :
    (∑ d ∈ ({none, tuplePrimeCoordinate r p} : Finset (Option ι)),
        ∑ e ∈ ({none, tuplePrimeCoordinate s p} : Finset (Option ι)),
          maynardHitLocalPair A B m p d e) =
      keep r p * keep s p * K p + dropCoeff r p * dropCoeff s p := by
    rw [maynard_hit_local_rescale A B m (hP p hp)]
    change
      _ =
        maynardHitRetained (A m) p (act r p) * maynardHitRetained (A m) p (act s p) *
            maynardHitCommonPair (A m) p (act r p) (act s p) +
          maynardHitOmitted (A m) p (act r p) * maynardHitOmitted (A m) p (act s p)
    dsimp only [act]
    generalize primeHitCoordinate A B m p (tuplePrimeCoordinate r p) = i
    generalize primeHitCoordinate A B m p (tuplePrimeCoordinate s p) = j
    cases i <;> cases j <;>
      simp only [maynardHitRetained, maynardHitOmitted, maynardHitCommonPair, zero_mul, mul_zero,
        zero_add, pow_two, add_comm]
  rw [Finset.prod_congr rfl hloc, Finset.prod_add]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  change
    ((∏ p ∈ V, keep r p) * (∏ p ∈ V, keep s p) * ∏ p ∈ V, K p) *
        ((∏ p ∈ P \ V, dropCoeff r p) * ∏ p ∈ P \ V, dropCoeff s p) =
      ((∏ p ∈ V, keep r p) * ∏ p ∈ P \ V, dropCoeff r p) *
        ((∏ p ∈ V, keep s p) * ∏ p ∈ P \ V, dropCoeff s p) *
        ∏ p ∈ V, K p
  ac_rfl

/-- Use a single ambient prime set for the hit main term and sum first
over the retained prime set. Each seed contributes a factor independent
of the other seed, followed by the common-prime pair kernel. -/
public theorem maynard_hit_main_retained {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W v R : ℕ) (m : ι) (T : Finset ℕ) (hAB : ∀ i, (A i).Coprime (B i))
    (hv : (A m * v + B m).Coprime W) :
    let S := maynardAffineInput A B W R
    let D := maynardDivisorTuples S R
    let coeff := maynardAffineCoeff A B W R
    let y (r : ι → ℕ) := maynardProfile (fun i ↦ Real.log (r i) / Real.log R)
    let ω := affineSieveRootCount Finset.univ A B
    let C := ((A m).totient : ℝ) / (((A m) * W).totient : ℝ) * T.card
    let P := (Finset.range (R + 1)).filter Nat.Prime
    let g (V : Finset ℕ) (r : ι → ℕ) :=
      (y r / sieveLocalDenom ω (∏ i, r i)) * maynardHitSeedWeight A B m P V r
    (∑ d ∈ D,
        ∑ e ∈ D,
          coeff d * coeff e *
            ((tuplePairRoot Finset.univ A B d e W v).elim 0
              (affinePrimeMain (A m) (B m) T (tuplePairModulus Finset.univ W d e)))) =
      C *
        ∑ V ∈ P.powerset,
          ∑ r ∈ S,
            g V r *
              ∑ s ∈ S,
                g V s *
                  ∏ p ∈ V,
                    maynardHitCommonPair (A m) p
                      (primeHitCoordinate A B m p (tuplePrimeCoordinate r p))
                      (primeHitCoordinate A B m p (tuplePrimeCoordinate s p)) := by
  intro S D coeff y ω C P g
  let b (r : ι → ℕ) := y r / sieveLocalDenom ω (∏ i, r i)
  let w (V : Finset ℕ) (r : ι → ℕ) := maynardHitSeedWeight A B m P V r
  let K (V : Finset ℕ) (r s : ι → ℕ) :=
    ∏ p ∈ V,
      maynardHitCommonPair (A m) p (primeHitCoordinate A B m p (tuplePrimeCoordinate r p))
        (primeHitCoordinate A B m p (tuplePrimeCoordinate s p))
  let f (r s : ι → ℕ) (p : ℕ) :=
    ∑ d ∈ ({none, tuplePrimeCoordinate r p} : Finset (Option ι)),
      ∑ e ∈ ({none, tuplePrimeCoordinate s p} : Finset (Option ι)), maynardHitLocalPair A B m p d e
  have hs (r : ι → ℕ) (hr : r ∈ S) := hit_input_support hr
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hsub (r : ι → ℕ) (hr : r ∈ S) : (∏ i, r i).primeFactors ⊆ P := by
    intro p hp
    obtain ⟨hpp, hpd, hn⟩ := Nat.mem_primeFactors.mp hp
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr
            (Nat.lt_succ_of_le ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpd).trans (hs r hr).2)),
          hpp⟩
  have hzero (r : ι → ℕ) (hr : r ∈ S) {p : ℕ} (hp : p ∉ (∏ i, r i).primeFactors) :
    tuplePrimeCoordinate r p = none := by
    have h : ¬∃ i, p ∈ (r i).primeFactors := fun ⟨i, hi⟩ ↦
      hp
        (Nat.primeFactors_mono (Finset.dvd_prod_of_mem r (Finset.mem_univ i)) (hs r hr).1.ne_zero
          hi)
    rw [tuplePrimeCoordinate, dite_eq_right h]
  have hprod (r : ι → ℕ) (hr : r ∈ S) (s : ι → ℕ) (hs' : s ∈ S) :
    (∏ p ∈ (∏ i, r i).primeFactors ∪ (∏ i, s i).primeFactors, f r s p) =
      ∑ V ∈ P.powerset, w V r * w V s * K V r s := by
    refine
      (Finset.prod_subset (Finset.union_subset (hsub r hr) (hsub s hs')) ?_).trans
        (maynard_hit_common_subsets A B r s m P hP)
    intro p _ hp
    dsimp only [f]
    rw [hzero r hr (fun h ↦ hp (Finset.mem_union_left _ h)),
      hzero s hs' (fun h ↦ hp (Finset.mem_union_right _ h)), maynard_hit_local_sum]
    rfl
  rw [maynard_hit_main_euler_prod A B W v R m T hAB hv]
  change
    (∑ r ∈ S,
        b r *
          ∑ s ∈ S, b s * (C * ∏ p ∈ (∏ i, r i).primeFactors ∪ (∏ i, s i).primeFactors, f r s p)) =
      _
  let term (V : Finset ℕ) (r s : ι → ℕ) := b r * b s * (w V r * w V s * K V r s)
  calc
    _ = C * ∑ r ∈ S, ∑ s ∈ S, ∑ V ∈ P.powerset, term V r s := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs' ↦ ?_
      rw [hprod r hr s hs']
      simp only [Finset.mul_sum]
      exact
        Finset.sum_congr rfl fun V _ ↦ by
          dsimp only [term]; ac_rfl
    _ = C * ∑ V ∈ P.powerset, ∑ r ∈ S, ∑ s ∈ S, term V r s := by
      refine congrArg (C * ·) ?_
      calc
        _ = ∑ r ∈ S, ∑ V ∈ P.powerset, ∑ s ∈ S, term V r s :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      refine congrArg (C * ·) (Finset.sum_congr rfl fun V _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
      change _ = g V r * ∑ s ∈ S, g V s * K V r s
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change b r * b s * (w V r * w V s * K V r s) = (b r * w V r) * ((b s * w V s) * K V r s)
      ac_rfl

end PseudoPrime.AnalyticNumberTheory.AGP
