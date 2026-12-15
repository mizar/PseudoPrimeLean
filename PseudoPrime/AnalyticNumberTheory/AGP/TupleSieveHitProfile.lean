/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveHitMain
public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveAssignment

/-! # Transformed profile coefficients of the Maynard prime-hit main term -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Eligible root representatives after excluding the root of the form
whose prime values are counted. -/
@[expose]
public noncomputable def maynardHitChoices {ι : Type*} [Fintype ι] (A B : ι → ℕ) (m : ι) (p : ℕ) :
    Finset ι :=
  (sievePrimeChoices Finset.univ A B p).filter (primeHitAllowed A B m p)

/-- Restrict the active coordinates of a seed to the retained primes. -/
@[expose]
public noncomputable def maynardHitRestriction {ι : Type*} (A B : ι → ℕ) (m : ι) (V : Finset ℕ)
    (r : ι → ℕ) (p : ↥V) : Option ι :=
  primeHitCoordinate A B m p.val (tuplePrimeCoordinate r p.val)

/-- Enumerate the permitted assignments of the retained primes.
Each entry is an actual coordinate, represented by a `some` value. -/
@[expose]
public noncomputable def maynardHitAssignments {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (m : ι) (V : Finset ℕ) : Finset (↥V → Option ι) :=
  Fintype.piFinset fun p ↦ (maynardHitChoices A B m p.val).image Option.some

/-- The transformed profile coefficient of a retained assignment is
the sum over all affine input tuples inducing that assignment. -/
@[expose]
public noncomputable def maynardHitProfileCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (W R : ℕ) (m : ι) (P V : Finset ℕ) (a : ↥V → Option ι) : ℝ :=
  ∑ r ∈ maynardAffineInput A B W R with maynardHitRestriction A B m V r = a,
    (maynardProfile (fun i ↦ Real.log (r i) / Real.log R) /
        sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i)) *
      maynardHitSeedWeight A B m P V r

/-- A seed with nonzero weight induces an eligible assignment at
every retained prime. -/
private theorem hit_restriction_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {A B r : ι → ℕ}
    {W R : ℕ} (m : ι) (P V : Finset ℕ) (hr : r ∈ maynardAffineInput A B W R)
    (h : maynardHitSeedWeight A B m P V r ≠ 0) :
    maynardHitRestriction A B m V r ∈ maynardHitAssignments A B m V := by
  have hs := (hit_input_support hr).1
  refine Fintype.mem_piFinset.mpr fun p ↦ ?_
  have hn : maynardHitRestriction A B m V r p ≠ none := by
    intro hn
    apply h
    rw [maynardHitSeedWeight, Finset.prod_eq_zero p.property ?_, zero_mul]
    change maynardHitRetained (A m) p.val (maynardHitRestriction A B m V r p) = 0
    rw [hn, maynardHitRetained]
  have hp : ∃ i, p.val ∈ (r i).primeFactors := by
    by_contra hnone
    apply hn
    rw [maynardHitRestriction, tuplePrimeCoordinate, dite_eq_right hnone, primeHitCoordinate]
  obtain ⟨i, hi⟩ := hp
  have hi' := tuple_prime_coordinate_eq hs hi
  have ha : primeHitAllowed A B m p.val i := by
    by_contra ha
    apply hn
    rw [maynardHitRestriction, hi', primeHitCoordinate, ite_eq_right ha]
  refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨maynard_input_prime_choice hr hi, ha⟩, ?_⟩
  rw [maynardHitRestriction, hi', primeHitCoordinate, ite_eq_left ha]

/-- Group a weighted finite sum by its image. Terms whose images lie
outside the enumerated index set are assumed to have weight zero. -/
private theorem sum_group_zero_off {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (w : α → ℝ) (hw : ∀ x ∈ S, f x ∉ T → w x = 0) (F : β → ℝ) :
    (∑ x ∈ S, w x * F (f x)) = ∑ b ∈ T, (∑ x ∈ S with f x = b, w x) * F b := by
  calc
    _ = ∑ x ∈ S with f x ∈ T, w x * F (f x) :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hn ↦ by
          rw [hw x hx (fun h ↦ hn (Finset.mem_filter.mpr ⟨hx, h⟩)), zero_mul]).symm
    _ = ∑ b ∈ T, ∑ x ∈ S with f x = b, w x * F (f x) :=
      (Finset.sum_fiberwise_eq_sum_filter S T f _).symm
    _ = _ :=
      Finset.sum_congr rfl fun b _ ↦ by
        rw [Finset.sum_mul]
        exact
          Finset.sum_congr rfl fun x hx ↦ congrArg (fun y ↦ w x * F y) (Finset.mem_filter.mp hx).2

/-- At fixed retained support, replace the two seed sums by sums over
the resulting coordinate assignments. The profile is transformed
separately in each of the two factors. -/
private theorem maynard_hit_group_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W R : ℕ) (m : ι) (P V : Finset ℕ) :
    let S := maynardAffineInput A B W R
    let y (r : ι → ℕ) := maynardProfile (fun i ↦ Real.log (r i) / Real.log R)
    let ω := affineSieveRootCount Finset.univ A B
    let g (r : ι → ℕ) := (y r / sieveLocalDenom ω (∏ i, r i)) * maynardHitSeedWeight A B m P V r
    let f := maynardHitRestriction A B m V
    let J := maynardHitAssignments A B m V
    let z := maynardHitProfileCoeff A B W R m P V
    let K (a b : ↥V → Option ι) := ∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)
    (∑ r ∈ S, g r * ∑ s ∈ S, g s * K (f r) (f s)) = ∑ a ∈ J, z a * ∑ b ∈ J, z b * K a b := by
  intro S y ω g f J z K
  have hf (r : ι → ℕ) (hr : r ∈ S) (ha : f r ∉ J) : g r = 0 := by
    have h : maynardHitSeedWeight A B m P V r = 0 :=
      not_not.mp (fun h ↦ ha (hit_restriction_mem m P V hr h))
    change _ * maynardHitSeedWeight A B m P V r = 0
    rw [h, mul_zero]
  have hz (a : ↥V → Option ι) : (∑ r ∈ S, g r * K a (f r)) = ∑ b ∈ J, z b * K a b :=
    sum_group_zero_off S J f g hf (K a)
  simp only [hz]
  exact sum_group_zero_off S J f g hf (fun a ↦ ∑ b ∈ J, z b * K a b)

/-- Express the prime-hit main term using the transformed profile
coefficients and a signed pair kernel on the retained assignments.
The affine progression main term and its distribution input are
unchanged by this finite reindexing. -/
public theorem maynard_hit_main_profile {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W v R : ℕ) (m : ι) (T : Finset ℕ) (hAB : ∀ i, (A i).Coprime (B i))
    (hv : (A m * v + B m).Coprime W) :
    let D := maynardDivisorTuples (maynardAffineInput A B W R) R
    let coeff := maynardAffineCoeff A B W R
    let C := ((A m).totient : ℝ) / (((A m) * W).totient : ℝ) * T.card
    let P := (Finset.range (R + 1)).filter Nat.Prime
    let J := maynardHitAssignments A B m
    let z := maynardHitProfileCoeff A B W R m P
    (∑ d ∈ D,
        ∑ e ∈ D,
          coeff d * coeff e *
            ((tuplePairRoot Finset.univ A B d e W v).elim 0
              (affinePrimeMain (A m) (B m) T (tuplePairModulus Finset.univ W d e)))) =
      C *
        ∑ V ∈ P.powerset,
          ∑ a ∈ J V,
            z V a * ∑ b ∈ J V, z V b * ∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p) := by
  intro D coeff C P J z
  rw [maynard_hit_main_retained A B W v R m T hAB hv]
  refine congrArg (C * ·) (Finset.sum_congr rfl fun V _ ↦ ?_)
  let f := maynardHitRestriction A B m V
  have he (r s : ι → ℕ) :
    (∏ p ∈ V,
        maynardHitCommonPair (A m) p (primeHitCoordinate A B m p (tuplePrimeCoordinate r p))
          (primeHitCoordinate A B m p (tuplePrimeCoordinate s p))) =
      ∏ p : ↥V, maynardHitCommonPair (A m) p.val (f r p) (f s p) :=
    (Finset.prod_coe_sort V
        (fun p ↦
          maynardHitCommonPair (A m) p (primeHitCoordinate A B m p (tuplePrimeCoordinate r p))
            (primeHitCoordinate A B m p (tuplePrimeCoordinate s p)))).symm
  simp only [he]
  exact maynard_hit_group_pair A B W R m P V

/-- Among the eligible indices, exactly one is removed when the hit
slope is invertible modulo the prime. When the prime divides the hit
slope the hit form has no root and no index is removed. -/
public theorem maynard_hit_removed_card {ι : Type*} [Fintype ι] (A B : ι → ℕ) (m : ι)
    (hAB : ∀ i, (A i).Coprime (B i)) {p : ℕ} (hp : p.Prime) :
    ((sievePrimeChoices Finset.univ A B p).filter (fun i ↦ ¬primeHitAllowed A B m p i)).card =
      if p ∣ A m then 0 else 1 := by
  classical
  let I := (Finset.univ : Finset ι)
  let J := sievePrimeChoices I A B p
  let D := J.filter (fun i ↦ ¬primeHitAllowed A B m p i)
  let L (i : ι) (u : ℕ) := A i * u + B i
  have hr (i : ι) (hi : i ∈ D) :
    ∃ u ∈ Finset.range p, sieveRootIndex I L p u = some i ∧ p ∣ L m u := by
    obtain ⟨hi, hcollision⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, u, hu, hchoice⟩ := Finset.mem_filter.mp hi
    have hroot := (sieve_root_index_spec hchoice).2
    exact ⟨u, hu, hchoice, (affine_hit_dvd_iff hp (hAB i) hroot).mpr (not_not.mp hcollision)⟩
  by_cases ha : p ∣ A m
  · rw [ite_eq_left ha]
    apply Finset.card_eq_zero.mpr
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_
    obtain ⟨u, _, _, hu⟩ := hr i hi
    exact (hp.coprime_iff_not_dvd.mp (affine_root_coprime_slope hp (hAB m) hu)) ha
  · rw [ite_eq_right ha]
    obtain ⟨u, hu⟩ := affine_root_exists (B := B m) hp.ne_zero (hp.coprime_iff_not_dvd.mpr ha).symm
    let v := u % p
    have hv : v ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt u hp.pos)
    have hvroot : p ∣ L m v :=
      Nat.modEq_zero_iff_dvd.mp
        ((((Nat.mod_modEq u p).mul_left (A m)).add_right (B m)).trans
          (Nat.modEq_zero_iff_dvd.mpr hu))
    obtain ⟨j, hj, hroot, hchoice⟩ :=
      sieve_root_index_exists (I := I) (L := L) ⟨m, Finset.mem_univ m, hvroot⟩
    refine Finset.card_eq_one.mpr ⟨j, ?_⟩
    ext i
    rw [Finset.mem_singleton]
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · obtain ⟨w, hw, hwi, hwroot⟩ := hr i hi
      have h :=
        affine_root_unique hp (hAB m) (Finset.mem_range.mp hw) (Finset.mem_range.mp hv) hwroot
          hvroot
      exact Option.some.inj (hwi.symm.trans ((congrArg (sieveRootIndex I L p) h).trans hchoice))
    · subst i
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hj, v, hv, hchoice⟩,
            not_not.mpr ((affine_hit_dvd_iff hp (hAB j) hroot).mp hvroot)⟩

/-- Removing the hit root reduces the totient factor and the number
of eligible coordinates by the same amount. Their difference is
the original diagonal denominator at the prime. -/
public theorem maynard_hit_factor_sub_card {ι : Type*} [Fintype ι] (A B : ι → ℕ) (m : ι)
    (hAB : ∀ i, (A i).Coprime (B i)) {p : ℕ} (hp : p.Prime) :
    (affinePrimeFactor (A m) p : ℝ) - (maynardHitChoices A B m p).card =
      (p : ℝ) - affineSieveRootCount Finset.univ A B p := by
  classical
  have hc :=
    Finset.card_filter_add_card_filter_not (s := sievePrimeChoices Finset.univ A B p)
      (primeHitAllowed A B m p)
  rw [maynard_hit_removed_card A B m hAB hp,
    sieve_prime_choices_card _ A B hp (fun i _ ↦ hAB i)] at hc
  change
    (maynardHitChoices A B m p).card + (if p ∣ A m then 0 else 1) =
      affineSieveRootCount Finset.univ A B p at hc
  by_cases h : p ∣ A m
  · rw [ite_eq_left h, Nat.add_zero] at hc
    rw [affinePrimeFactor, ite_eq_left h, hc]
  · rw [ite_eq_right h] at hc
    have hc' :
      ((maynardHitChoices A B m p).card : ℝ) + 1 =
        (affineSieveRootCount Finset.univ A B p : ℝ) := by
      exact_mod_cast hc
    rw [affinePrimeFactor, ite_eq_right h, Nat.cast_sub hp.one_le, Nat.cast_one]
    linarith only [hc']

/-- Summing over the allowed hit coordinates on one side of a fixed
prime gives exactly the original denominator of the parametric sieve. -/
private theorem maynard_hit_local_row {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ) (m : ι)
    (hAB : ∀ i, (A i).Coprime (B i)) {p : ℕ} (hp : p.Prime) {i : ι}
    (hi : i ∈ maynardHitChoices A B m p) :
    (∑ j ∈ (maynardHitChoices A B m p).image Option.some, maynardHitCommonPair (A m) p (some i) j) =
      (p : ℝ) - affineSieveRootCount Finset.univ A B p := by
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  calc
    _ = ∑ j ∈ maynardHitChoices A B m p, sieveAssignmentFactor (affinePrimeFactor (A m) p) i j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : i = j
      · rw [maynardHitCommonPair, sieveAssignmentFactor, ite_eq_left h, ite_eq_left h]
      · rw [maynardHitCommonPair, sieveAssignmentFactor, ite_eq_right h, ite_eq_right h]
    _ = _ := (sieve_assignment_factor_sum _ hi _).trans (maynard_hit_factor_sub_card A B m hAB hp)

/-- Freezing the transformed profile in a row over a fixed retained
prime set gives the same denominator as in the parameter moment. -/
public theorem maynard_hit_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ) (m : ι)
    (hAB : ∀ i, (A i).Coprime (B i)) (V : Finset ℕ) (hV : ∀ p ∈ V, p.Prime) {a : ↥V → Option ι}
    (ha : a ∈ maynardHitAssignments A B m V) :
    (∑ b ∈ maynardHitAssignments A B m V, ∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)) =
      (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ p ∈ V, p) : ℝ) := by
  let ω := affineSieveRootCount Finset.univ A B
  let J (p : ↥V) := (maynardHitChoices A B m p.val).image Option.some
  change (∑ b ∈ Fintype.piFinset J, ∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)) = _
  rw [← Finset.prod_univ_sum J (fun p j ↦ maynardHitCommonPair (A m) p.val (a p) j)]
  calc
    _ = ∏ p : ↥V, ((p.val : ℝ) - ω p.val) := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp ha p)
      rw [← he]
      exact maynard_hit_local_row A B m hAB (hV _ p.property) hi
    _ = ∏ p ∈ V, ((p : ℝ) - ω p) := Finset.prod_coe_sort V (fun p : ℕ ↦ (p : ℝ) - ω p)
    _ = _ := by
      rw [sieveLocalDenom, Nat.primeFactors_prod hV, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hω : ω p ≤ p :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range p)
      exact (Nat.cast_sub hω).symm

/-- When an unretained prime is assigned to a coordinate, summing its
signed coefficient over the eligible coordinates gives the reciprocal
of `p-1` if the hit slope is invertible, and zero otherwise. The
denominator of the original profile is included in the coefficient. -/
public theorem maynard_hit_omitted_sum {ι : Type*} [Fintype ι] (A B : ι → ℕ) (m : ι)
    (hAB : ∀ i, (A i).Coprime (B i)) {p : ℕ} (hp : p.Prime)
    (hsize : affineSieveRootCount Finset.univ A B p < p) :
    (∑ i ∈ sievePrimeChoices Finset.univ A B p,
        maynardHitOmitted (A m) p (primeHitCoordinate A B m p (some i)) /
          ((p : ℝ) - affineSieveRootCount Finset.univ A B p)) =
      if p ∣ A m then 0 else 1 / ((p : ℝ) - 1) := by
  classical
  let J := sievePrimeChoices Finset.univ A B p
  let G := maynardHitChoices A B m p
  let E := J.filter fun i ↦ ¬primeHitAllowed A B m p i
  let w := (affineSieveRootCount Finset.univ A B p : ℝ)
  let g := (affinePrimeFactor (A m) p : ℝ)
  have hpos : 0 < (p : ℝ) - w := sub_pos.mpr (Nat.cast_lt.mpr hsize)
  have hcard := maynard_hit_removed_card A B m hAB hp
  have hdiff := maynard_hit_factor_sub_card A B m hAB hp
  have hsum :
    (∑ i ∈ J, maynardHitOmitted (A m) p (primeHitCoordinate A B m p (some i))) =
      (G.card : ℝ) * (1 - (p : ℝ) / g) + E.card := by
    rw [← Finset.sum_filter_add_sum_filter_not J (primeHitAllowed A B m p)]
    change
      (∑ i ∈ G, maynardHitOmitted (A m) p (primeHitCoordinate A B m p (some i))) +
          (∑ i ∈ E, maynardHitOmitted (A m) p (primeHitCoordinate A B m p (some i))) =
        _
    have hG (i : ι) (hi : i ∈ G) :
      maynardHitOmitted (A m) p (primeHitCoordinate A B m p (some i)) = 1 - (p : ℝ) / g := by
      have ha := (Finset.mem_filter.mp hi).2
      rw [primeHitCoordinate, ite_eq_left ha, maynardHitOmitted]
    have hE (i : ι) (hi : i ∈ E) :
      maynardHitOmitted (A m) p (primeHitCoordinate A B m p (some i)) = 1 := by
      have ha := (Finset.mem_filter.mp hi).2
      rw [primeHitCoordinate, ite_eq_right ha, maynardHitOmitted]
    rw [Finset.sum_congr rfl hG, Finset.sum_congr rfl hE]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  change
    (∑ i ∈ J, maynardHitOmitted (A m) p (primeHitCoordinate A B m p (some i)) / ((p : ℝ) - w)) = _
  rw [← Finset.sum_div, hsum]
  change g - (G.card : ℝ) = (p : ℝ) - w at hdiff
  change E.card = _ at hcard
  by_cases h : p ∣ A m
  · have hg : g = p := by
      dsimp only [g]
      rw [affinePrimeFactor, ite_eq_left h]
    rw [hg, div_self (Nat.cast_ne_zero.mpr hp.ne_zero), sub_self, mul_zero, hcard, ite_eq_left h,
      Nat.cast_zero, add_zero, zero_div, ite_eq_left h]
  · have hg : g = (p : ℝ) - 1 := by
      dsimp only [g]
      rw [affinePrimeFactor, ite_eq_right h, Nat.cast_sub hp.one_le, Nat.cast_one]
    have hg₀ : g ≠ 0 := by
      rw [hg]; exact (sub_pos.mpr (Nat.one_lt_cast.mpr hp.one_lt)).ne'
    have hb : 1 - (p : ℝ) / g = -(1 / g) := by
      rw [← neg_div]
      apply (eq_div_iff hg₀).mpr
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hg₀, hg]
      ring
    rw [ite_eq_right h, hcard, ite_eq_right h, Nat.cast_one, hb, ← hg]
    apply (div_eq_iff hpos.ne').mpr
    rw [← hdiff]
    rw [mul_sub, one_div_mul_cancel hg₀, mul_neg, mul_comm (G.card : ℝ), sub_eq_neg_add]

/-- On the reconstructed tuple, the multiplicative input weight can
be computed over the primes of the seed product. Primes outside this
support are omitted and contribute one. -/
private theorem hit_seed_on_prime_assignment {ι : Type*} (A B : ι → ℕ) (m : ι) {n : ℕ}
    {P V : Finset ℕ} (hP : n.primeFactors ⊆ P) (hV : V ⊆ n.primeFactors) (b : ↥n.primeFactors → ι) :
    maynardHitSeedWeight A B m P V (primeAssignmentTuple b) =
      ∏ p : ↥n.primeFactors,
        if p.val ∈ V then
          maynardHitRetained (A m) p.val (primeHitCoordinate A B m p.val (some (b p)))
        else maynardHitOmitted (A m) p.val (primeHitCoordinate A B m p.val (some (b p))) := by
  classical
  let r := primeAssignmentTuple b
  have hp (p : ↥n.primeFactors) : tuplePrimeCoordinate r p.val = some (b p) := by
    have he (i : ι) :=
      prime_assignment_mem_factors b (fun _ h ↦ (Nat.mem_primeFactors.mp h).1) (i := i) (p := p.val)
    have hx : ∃ i, p.val ∈ (r i).primeFactors := ⟨b p, (he (b p)).mpr ⟨p.property, rfl⟩⟩
    rw [tuplePrimeCoordinate, dite_eq_left hx]
    obtain ⟨_, hi⟩ := (he hx.choose).mp hx.choose_spec
    exact congrArg some hi.symm
  have hp₀ (p : ℕ) (h : p ∉ n.primeFactors) : tuplePrimeCoordinate r p = none := by
    have hn : ¬∃ i, p ∈ (r i).primeFactors := fun ⟨i, hi⟩ ↦
      h (((prime_assignment_mem_factors b (fun _ h ↦ (Nat.mem_primeFactors.mp h).1)).mp hi).choose)
    rw [tuplePrimeCoordinate, dite_eq_right hn]
  let x (p : ℕ) := primeHitCoordinate A B m p (tuplePrimeCoordinate r p)
  let f (p : ℕ) :=
    if p ∈ V then maynardHitRetained (A m) p (x p) else maynardHitOmitted (A m) p (x p)
  have haux :
    (∏ p ∈ V, maynardHitRetained (A m) p (x p)) * (∏ p ∈ P \ V, maynardHitOmitted (A m) p (x p)) =
      ∏ p ∈ P, f p := by
    rw [← Finset.prod_sdiff (f := f) (hV.trans hP), mul_comm (∏ p ∈ P \ V, f p)]
    congr 1
    · exact Finset.prod_congr rfl fun p hp ↦ (ite_eq_left hp).symm
    · exact Finset.prod_congr rfl fun p hp ↦ (ite_eq_right (Finset.mem_sdiff.mp hp).2).symm
  change
    (∏ p ∈ V, maynardHitRetained (A m) p (x p)) * (∏ p ∈ P \ V, maynardHitOmitted (A m) p (x p)) = _
  rw [haux]
  calc
    _ = ∏ p ∈ n.primeFactors, f p := by
      symm
      refine Finset.prod_subset hP fun p _ h ↦ ?_
      dsimp only [f, x]
      rw [ite_eq_right (fun hp ↦ h (hV hp)), hp₀ p h, primeHitCoordinate, maynardHitOmitted]
    _ = ∏ p : ↥n.primeFactors, f p.val := (Finset.prod_coe_sort _ f).symm
    _ = _ := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      dsimp only [f, x]
      rw [hp p]

/-- The local seed weight with a prescribed retained assignment.
A retained prime has weight only at the prescribed coordinate.
An unretained prime uses the omitted weight of its active coordinate. -/
@[expose]
public noncomputable def maynardHitSeedFactor {ι : Type*} [DecidableEq ι] (A B : ι → ℕ) (m : ι)
    {V : Finset ℕ} (a : ↥V → Option ι) (p : ℕ) (i : ι) : ℝ :=
  if hp : p ∈ V then
    if primeHitCoordinate A B m p (some i) = a ⟨p, hp⟩ then (p : ℝ) / affinePrimeFactor (A m) p
    else 0
  else maynardHitOmitted (A m) p (primeHitCoordinate A B m p (some i))

/-- At a fixed seed product, the sum with an arbitrary test function
can be written as independent local assignment weights times that
test function evaluated on the reconstructed tuple. -/
public theorem maynard_hit_seed_fibre_weighted {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (m : ι) (hAB : ∀ i, (A i).Coprime (B i)) {W R n : ℕ} (hn : Squarefree n) (hnR : n ≤ R)
    (hW : W.Coprime n) (hlarge : ∀ p ∈ n.primeFactors, 2 * Fintype.card ι < p) {P V : Finset ℕ}
    (hP : n.primeFactors ⊆ P) (hV : V ⊆ n.primeFactors) {a : ↥V → Option ι}
    (ha : a ∈ maynardHitAssignments A B m V) (F : (ι → ℕ) → ℝ) :
    let S := maynardAffineInput A B W R
    let Q := n.primeFactors
    (∑ r ∈ S with (∏ i, r i) = n ∧ maynardHitRestriction A B m V r = a,
        maynardHitSeedWeight A B m P V r * F r) =
      ∑ b ∈ Fintype.piFinset (fun p : ↥Q ↦ sievePrimeChoices Finset.univ A B p.val),
        (∏ p : ↥Q, maynardHitSeedFactor A B m a p.val (b p)) * F (primeAssignmentTuple b) := by
  intro S Q
  classical
  let act (p : ℕ) (i : ι) := primeHitCoordinate A B m p (some i)
  let l (p : ↥Q) (i : ι) := maynardHitSeedFactor A B m a p.val i
  have hprime : ∀ p ∈ Q, p.Prime := fun _ h ↦ Nat.prime_of_mem_primeFactors h
  have hsel (b : ↥Q → ι) (p : ↥V) :
    maynardHitRestriction A B m V (primeAssignmentTuple b) p =
      act p.val (b ⟨p.val, hV p.property⟩) := by
    have hprod : (∏ i, primeAssignmentTuple b i) = n :=
      (prime_assignment_prod b).trans (Nat.prod_primeFactors_of_squarefree hn)
    have hr : Squarefree (∏ i, primeAssignmentTuple b i) := hprod ▸ hn
    have hp := (prime_assignment_mem_factors b hprime).mpr ⟨hV p.property, rfl⟩
    rw [maynardHitRestriction, tuple_prime_coordinate_eq hr hp]
  have hfun (b : ↥Q → ι) :
    (if maynardHitRestriction A B m V (primeAssignmentTuple b) = a then
        maynardHitSeedWeight A B m P V (primeAssignmentTuple b)
      else 0) =
      ∏ p, l p (b p) := by
    by_cases hb : maynardHitRestriction A B m V (primeAssignmentTuple b) = a
    · rw [ite_eq_left hb, hit_seed_on_prime_assignment A B m hP hV]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      by_cases hp : p.val ∈ V
      · have h : act p.val (b p) = a ⟨p.val, hp⟩ :=
          (hsel b ⟨p.val, hp⟩).symm.trans (congrFun hb ⟨p.val, hp⟩)
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp ha ⟨p.val, hp⟩)
        rw [ite_eq_left hp]
        change maynardHitRetained (A m) p.val (act p.val (b p)) = l p (b p)
        dsimp only [l, maynardHitSeedFactor]
        rw [dite_eq_left hp, ite_eq_left h, h, ← hi, maynardHitRetained]
      · rw [ite_eq_right hp]
        simp only [l, maynardHitSeedFactor, dite_eq_right hp]
    · rw [ite_eq_right hb]
      have h : ¬∀ p, maynardHitRestriction A B m V (primeAssignmentTuple b) p = a p := fun h ↦
        hb (funext h)
      obtain ⟨p, hp⟩ := not_forall.mp h
      refine (Finset.prod_eq_zero (Finset.mem_univ (⟨p.val, hV p.property⟩ : ↥Q)) ?_).symm
      dsimp only [l, maynardHitSeedFactor]
      rw [dite_eq_left p.property]
      have hn : ¬act p.val (b ⟨p.val, hV p.property⟩) = a p := fun h ↦ hp ((hsel b p).trans h)
      exact ite_eq_right hn
  rw [← Finset.filter_filter, Finset.sum_filter (s := S.filter (fun r ↦ (∏ i, r i) = n))]
  rw [sum_maynard_product_fibre A B hAB hn hnR hW hlarge]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← hfun b]
  split
  · rfl
  · rw [zero_mul]

/-- On a fixed seed product, transform the retained assignment by
independent choices at the remaining primes. Their signed masses are
explicit. This evaluates the coefficient with the sampled profile
held fixed on the fibre. -/
public theorem maynard_hit_seed_fibre_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (m : ι) (hAB : ∀ i, (A i).Coprime (B i)) {W R n : ℕ} (hn : Squarefree n) (hnR : n ≤ R)
    (hW : W.Coprime n) (hlarge : ∀ p ∈ n.primeFactors, 2 * Fintype.card ι < p) {P V : Finset ℕ}
    (hP : n.primeFactors ⊆ P) (hV : V ⊆ n.primeFactors) {a : ↥V → Option ι}
    (ha : a ∈ maynardHitAssignments A B m V) :
    let S := maynardAffineInput A B W R
    let ω := affineSieveRootCount Finset.univ A B
    (∑ r ∈ S with (∏ i, r i) = n ∧ maynardHitRestriction A B m V r = a,
        maynardHitSeedWeight A B m P V r) =
      (∏ p ∈ V, (p : ℝ) / affinePrimeFactor (A m) p) *
        ∏ p ∈ n.primeFactors \ V, ((p : ℝ) - ω p) * (if p ∣ A m then 0 else 1 / ((p : ℝ) - 1)) := by
  intro S ω
  let Q := n.primeFactors
  let J (p : ↥Q) := sievePrimeChoices Finset.univ A B p.val
  let act (p : ℕ) (i : ι) := primeHitCoordinate A B m p (some i)
  let u (p : ℕ) := (p : ℝ) / affinePrimeFactor (A m) p
  let l (p : ↥Q) (i : ι) := maynardHitSeedFactor A B m a p.val i
  have hprime : ∀ p ∈ Q, p.Prime := fun _ h ↦ Nat.prime_of_mem_primeFactors h
  have hsum (p : ↥Q) :
    (∑ i ∈ J p, l p i) =
      if p.val ∈ V then u p.val
      else ((p.val : ℝ) - ω p.val) * (if p.val ∣ A m then 0 else 1 / ((p.val : ℝ) - 1)) := by
    by_cases hp : p.val ∈ V
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp ha ⟨p.val, hp⟩)
      have hJ : i ∈ J p := (Finset.mem_filter.mp hi).1
      have hallowed := (Finset.mem_filter.mp hi).2
      have hmatch (j : ι) : (act p.val j = a ⟨p.val, hp⟩) ↔ j = i := by
        rw [← he]
        by_cases hj : primeHitAllowed A B m p.val j
        · simp only [act, primeHitCoordinate, ite_eq_left hj, Option.some.injEq]
        · have hl : act p.val j ≠ some i := by
            dsimp only [act]
            rw [primeHitCoordinate, ite_eq_right hj]
            exact fun h ↦ Option.some_ne_none _ h.symm
          exact iff_of_false hl (fun h ↦ hj (h ▸ hallowed))
      have hlocal (j : ι) : l p j = if j = i then u p.val else 0 := by
        dsimp only [l, maynardHitSeedFactor]
        rw [dite_eq_left hp]
        change (if act p.val j = a ⟨p.val, hp⟩ then u p.val else 0) = _
        simp only [hmatch]
      simp only [ite_eq_left hp, hlocal, Finset.sum_ite_eq', ite_eq_left hJ]
    · have hω := affine_sieve_root_count_le Finset.univ A B (hprime _ p.property) (fun i _ ↦ hAB i)
      have hd : ω p.val < p.val :=
        hω.trans_lt
          (by
            rw [Finset.card_univ]
            calc
              _ ≤ Fintype.card ι + Fintype.card ι := Nat.le_add_right _ _
              _ = 2 * Fintype.card ι := (two_mul _).symm
              _ < _ := hlarge _ p.property)
      have hs := maynard_hit_omitted_sum A B m hAB (hprime _ p.property) hd
      rw [← Finset.sum_div] at hs
      simp only [l, maynardHitSeedFactor, dite_eq_right hp, ite_eq_right hp]
      exact ((div_eq_iff (sub_pos.mpr (Nat.cast_lt.mpr hd)).ne').mp hs).trans (mul_comm _ _)
  let f (p : ℕ) :=
    if p ∈ V then u p else ((p : ℝ) - ω p) * (if p ∣ A m then 0 else 1 / ((p : ℝ) - 1))
  have h := maynard_hit_seed_fibre_weighted A B m hAB hn hnR hW hlarge hP hV ha (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  rw [← Finset.prod_univ_sum J l]
  calc
    _ = ∏ p : ↥Q, f p.val := Finset.prod_congr rfl fun p _ ↦ hsum p
    _ = ∏ p ∈ Q, f p := Finset.prod_coe_sort Q f
    _ = _ := by
      change (∏ p ∈ n.primeFactors, f p) = _
      rw [← Finset.prod_sdiff (f := f) hV, mul_comm (∏ p ∈ n.primeFactors \ V, f p)]
      congr 1
      · exact Finset.prod_congr rfl fun _ hp ↦ ite_eq_left hp
      · exact Finset.prod_congr rfl fun _ hp ↦ ite_eq_right (Finset.mem_sdiff.mp hp).2

/-- Once divided by the original sieve denominator, the fixed-product
fibre has one retained factor and a one-dimensional totient weight
on the remaining squarefree product. -/
public theorem maynard_hit_normalized_fibre {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (m : ι) (hAB : ∀ i, (A i).Coprime (B i)) {W R n : ℕ} (hn : Squarefree n) (hnR : n ≤ R)
    (hW : W.Coprime n) (hlarge : ∀ p ∈ n.primeFactors, 2 * Fintype.card ι < p) {P V : Finset ℕ}
    (hP : n.primeFactors ⊆ P) (hV : V ⊆ n.primeFactors) {a : ↥V → Option ι}
    (ha : a ∈ maynardHitAssignments A B m V) :
    let S := maynardAffineInput A B W R
    let ω := affineSieveRootCount Finset.univ A B
    (∑ r ∈ S with (∏ i, r i) = n ∧ maynardHitRestriction A B m V r = a,
        maynardHitSeedWeight A B m P V r / (sieveLocalDenom ω n : ℝ)) =
      (∏ p ∈ V, ((p : ℝ) / affinePrimeFactor (A m) p) / ((p : ℝ) - ω p)) *
        ∏ p ∈ n.primeFactors \ V, if p ∣ A m then 0 else 1 / ((p : ℝ) - 1) := by
  intro S ω
  let d (p : ℕ) := (p : ℝ) - ω p
  let g (p : ℕ) := (p : ℝ) / affinePrimeFactor (A m) p
  let f (p : ℕ) := if p ∣ A m then (0 : ℝ) else 1 / ((p : ℝ) - 1)
  have hω (p : ℕ) (hp : p ∈ n.primeFactors) : ω p < p := by
    have hw :=
      affine_sieve_root_count_le Finset.univ A B (Nat.prime_of_mem_primeFactors hp)
        (fun i _ ↦ hAB i)
    have hk : Fintype.card ι ≤ 2 * Fintype.card ι := by
      rw [two_mul]
      exact Nat.le_add_right _ _
    exact (hw.trans (Finset.card_univ.trans_le hk)).trans_lt (hlarge p hp)
  have hden : (sieveLocalDenom ω n : ℝ) = (∏ p ∈ V, d p) * ∏ p ∈ n.primeFactors \ V, d p := by
    rw [sieveLocalDenom, Nat.cast_prod, mul_comm (∏ p ∈ V, d p), Finset.prod_sdiff (f := d) hV]
    exact Finset.prod_congr rfl fun p hp ↦ Nat.cast_sub (hω p hp).le
  rw [← Finset.sum_div, maynard_hit_seed_fibre_sum A B m hAB hn hnR hW hlarge hP hV ha, hden]
  change
    ((∏ p ∈ V, g p) * ∏ p ∈ n.primeFactors \ V, d p * f p) /
        ((∏ p ∈ V, d p) * ∏ p ∈ n.primeFactors \ V, d p) =
      (∏ p ∈ V, g p / d p) * ∏ p ∈ n.primeFactors \ V, f p
  rw [← div_mul_div_comm, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  refine congrArg ((∏ p ∈ V, g p / d p) * ·) (Finset.prod_congr rfl fun p hp ↦ ?_)
  rw [mul_comm,
    mul_div_cancel_right₀ _ (sub_pos.mpr (Nat.cast_lt.mpr (hω p (Finset.mem_sdiff.mp hp).1))).ne']

end PseudoPrime.AnalyticNumberTheory.AGP
