/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveHitRows
public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveDiagonal
public import PseudoPrime.NumberTheory.PrimeProducts

/-! # Euler convolution over the remaining prime-hit coordinates -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The local exponent vector at a prime used by an assignment is the
unit vector of its assigned coordinate. Squarefreeness of the product
ensures that the nonzero exponent is one. -/
private theorem assignment_factorization_unit {τ : Type*} [DecidableEq τ]
    {V : Finset ℕ} (hV : ∀ p ∈ V, p.Prime) (a : ↥V → τ) (p : ↥V)
    (hs : ∀ i, Squarefree (primeAssignmentTuple a i)) :
    (fun i ↦ (primeAssignmentTuple a i).factorization p.val) =
      fun i ↦ if i = a p then 1 else 0 := by
  funext i
  have hp := hV p.val p.property
  by_cases hi : i = a p
  · have hm : p.val ∈ (primeAssignmentTuple a i).primeFactors :=
      (prime_assignment_mem_factors a hV).mpr ⟨p.property, hi.symm⟩
    rw [ite_eq_left hi, Nat.factorization_eq_one_of_squarefree (hs i)
      hp (Nat.dvd_of_mem_primeFactors hm)]
  · have hm : p.val ∉ (primeAssignmentTuple a i).primeFactors := by
      intro h
      obtain ⟨hp', h'⟩ := (prime_assignment_mem_factors a hV).mp h
      exact hi h'.symm
    rw [ite_eq_right hi]
    exact Finsupp.notMem_support_iff.mp
      (show p.val ∉ (primeAssignmentTuple a i).factorization.support from hm)

/-- A sum indexed by prime subsets and coordinate assignments equals
the squarefree Euler sum on a positive tuple box. The local weights
are constant on each permitted coordinate set, and vanish outside it. -/
public theorem squarefree_euler_assignment_sum {τ : Type*} [Fintype τ] [DecidableEq τ]
    {P₀ P : Finset ℕ} (hsub : P ⊆ P₀) (hP₀ : ∀ p ∈ P₀, p.Prime) {R : ℕ}
    (hcover : ∀ p, p.Prime → p ≤ R → p ∈ P₀)
    (J : ℕ → Finset τ) (γ : ℕ → ℝ) (hγ : ∀ p ∈ P, γ p ≠ 0) (f : (τ → ℕ) → ℝ) :
    let Bx := Fintype.piFinset (fun _ : τ ↦ Finset.Icc 1 R)
    let α (p : ℕ) (i : τ) := if p ∈ P ∧ i ∈ J p then γ p else 0
    (∑ V ∈ P.powerset with (∏ p ∈ V, p) ≤ R,
      (∏ p ∈ V, γ p) * ∑ a ∈ Fintype.piFinset (fun p : ↥V ↦ J p.val),
        f (primeAssignmentTuple a)) =
      ∑ r ∈ Bx with (∏ i, r i) ≤ R,
        f r * ∏ p ∈ P₀, squarefreeEulerWeight (α p) (fun i ↦ (r i).factorization p) := by
  intro Bx α
  classical
  let U := P.powerset.filter fun V ↦ (∏ p ∈ V, p) ≤ R
  let S := U.sigma (fun V ↦ Fintype.piFinset (fun p : ↥V ↦ J p.val))
  let T := Bx.filter fun r ↦ (∏ i, r i) ≤ R
  let W (r : τ → ℕ) := ∏ p ∈ P₀, squarefreeEulerWeight (α p) (fun i ↦ (r i).factorization p)
  let T' := T.filter fun r ↦ W r ≠ 0
  have hfilter : (∑ r ∈ T', f r * W r) = ∑ r ∈ T, f r * W r := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hn ↦ ?_
    by_cases h : W r = 0
    · rw [h, mul_zero]
    · exact (hn (Finset.mem_filter.mpr ⟨hr, h⟩)).elim
  let t (v : Sigma (fun V : Finset ℕ ↦ ↥V → τ)) := primeAssignmentTuple v.2
  have hpos (v : Sigma (fun V : Finset ℕ ↦ ↥V → τ)) (hv : v ∈ S) (i : τ) : 0 < t v i := by
    have hV := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hv).1).1
    exact Finset.prod_pos fun p _ ↦ (hP₀ p.val (hsub (hV p.property))).pos
  have hdata (v : Sigma (fun V : Finset ℕ ↦ ↥V → τ)) (hv : v ∈ S) :
      Squarefree (∏ i, t v i) ∧ (∏ i, t v i).primeFactors = v.1 := by
    have hV := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hv).1).1
    rw [show (∏ i, t v i) = ∏ p ∈ v.1, p from prime_assignment_prod v.2]
    exact NumberTheory.PrimeProducts.squarefree_prime_product_primeFactors v.1
      (fun p hp ↦ hP₀ p (hsub (hV hp)))
  have he (v : Sigma (fun V : Finset ℕ ↦ ↥V → τ)) (hv : v ∈ S) :
      W (t v) = ∏ p ∈ v.1, γ p := by
    have hV := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hv).1).1
    have hj := (Finset.mem_sigma.mp hv).2
    have hprime (p : ℕ) (hp : p ∈ v.1) := hP₀ p (hsub (hV hp))
    have hs (i : τ) : Squarefree (primeAssignmentTuple v.2 i) :=
      (hdata v hv).1.squarefree_of_dvd (Finset.dvd_prod_of_mem (t v) (Finset.mem_univ i))
    dsimp only [W]
    rw [← Finset.prod_subset (hV.trans hsub) (fun p _ hp ↦
      euler_weight_eq_one_off (fun i ↦ (hpos v hv i).ne')
        (fun h ↦ hp ((hdata v hv).2 ▸ h)) _)]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [assignment_factorization_unit hprime v.2 ⟨p, hp⟩ hs, squarefree_euler_weight_unit]
    exact ite_eq_left ⟨hV hp, Fintype.mem_piFinset.mp hj ⟨p, hp⟩⟩
  have hmaps (v : Sigma (fun V : Finset ℕ ↦ ↥V → τ)) (hv : v ∈ S) : t v ∈ T' := by
    have hVr := Finset.mem_filter.mp (Finset.mem_sigma.mp hv).1
    have hprod : (∏ i, t v i) ≤ R := (prime_assignment_prod v.2).trans_le hVr.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      (fun i ↦ Finset.mem_Icc.mpr ⟨hpos v hv i, ?_⟩), hprod⟩, ?_⟩
    · exact (Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ hpos v hv i)
        (Finset.dvd_prod_of_mem (t v) (Finset.mem_univ i))).trans hprod
    · rw [he v hv]
      exact Finset.prod_ne_zero_iff.mpr fun p hp ↦ hγ p (Finset.mem_powerset.mp hVr.1 hp)
  have hbij : (∑ v ∈ S, f (t v) * ∏ p ∈ v.1, γ p) = ∑ r ∈ T', f r * W r := by
    apply Finset.sum_bij (fun v _ ↦ t v) hmaps
    · rintro ⟨V, a⟩ ha ⟨V', a'⟩ ha' h
      have hVa : V = V' := ((hdata ⟨V, a⟩ ha).2).symm.trans
        ((congrArg (fun r : τ → ℕ ↦ (∏ i, r i).primeFactors) h).trans (hdata ⟨V', a'⟩ ha').2)
      subst V'
      congr 1
      funext p
      have hV := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).1).1
      have hpr (q : ℕ) (hq : q ∈ V) := hP₀ q (hsub (hV hq))
      have hmem : p.val ∈ (primeAssignmentTuple a (a p)).primeFactors :=
        (prime_assignment_mem_factors a hpr).mpr ⟨p.property, rfl⟩
      have hmem' : p.val ∈ (primeAssignmentTuple a' (a p)).primeFactors := by
        change primeAssignmentTuple a = primeAssignmentTuple a' at h
        rwa [← h]
      obtain ⟨hp, hcoord⟩ := (prime_assignment_mem_factors a' hpr).mp hmem'
      exact hcoord.symm
    · intro r hr
      obtain ⟨hrT, hw⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrB, hrR⟩ := Finset.mem_filter.mp hrT
      have hr₀ (i : τ) : r i ≠ 0 :=
        Nat.ne_of_gt (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hrB i)).1
      let V := (∏ i, r i).primeFactors
      have hV₀ : V ⊆ P₀ := fun p hp ↦
        let ⟨hpr, hpd, hn⟩ := Nat.mem_primeFactors.mp hp
        hcover p hpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpd).trans hrR)
      have hlocal (p : ℕ) (hp : p ∈ V) :
          squarefreeEulerWeight (α p) (fun i ↦ (r i).factorization p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hw p (hV₀ hp)
      obtain ⟨hs, a, ha, he⟩ := squarefree_euler_tuple_decode α hr₀ hlocal
      have ha' (p : ↥V) : p.val ∈ P ∧ a p ∈ J p.val := by
        by_contra hn
        exact ha p (ite_eq_right hn)
      refine ⟨⟨V, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (fun p hp ↦ (ha' ⟨p, hp⟩).1), ?_⟩,
        Fintype.mem_piFinset.mpr (fun p ↦ (ha' p).2)⟩, he⟩
      exact (Nat.prod_primeFactors_of_squarefree hs).trans_le hrR
    · intro v hv
      rw [he v hv]
  calc
    _ = ∑ v ∈ S, f (t v) * ∏ p ∈ v.1, γ p := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun V _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    _ = _ := hbij.trans hfilter


/-- The retained choices viewed as coordinates different from the hit
coordinate. -/
@[expose] public noncomputable def maynardHitOtherChoices {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A B : ι → ℕ) (m : ι) (p : ℕ) : Finset {i // i ≠ m} :=
  (maynardHitChoices A B m p).subtype (fun i ↦ i ≠ m)

/-- Restore the hit coordinate at zero before taking a unit slice.
The input has coordinates indexed by the complement of the hit. -/
@[expose] public def maynardHitExtend {ι : Type*} [DecidableEq ι]
    (m : ι) (x : {i // i ≠ m} → ℝ) (i : ι) : ℝ :=
  if hi : i ≠ m then x ⟨i, hi⟩ else 0

/-- The squared unit hit slice evaluated on the logarithms of a tuple
in the remaining coordinates. -/
@[expose] public noncomputable def maynardHitOtherSample {ι : Type*}
    [Fintype ι] [DecidableEq ι] (R : ℕ) (m : ι) (r : {i // i ≠ m} → ℕ) : ℝ :=
  maynardHitSliceIntegral m
    (maynardHitExtend m (fun i ↦ Real.log (r i) / Real.log R)) ^ 2

/-- The local coefficient in the reduced squarefree Euler sum is the
inverse retained denominator on an allowed choice, and zero elsewhere. -/
@[expose] public noncomputable def maynardHitOtherAlpha {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A B : ι → ℕ) (W R : ℕ) (m : ι) (p : ℕ)
    (i : {i // i ≠ m}) : ℝ :=
  if p ∈ maynardHitPrimeSupport (Fintype.card ι) W R ∧ i ∈ maynardHitOtherChoices A B m p
  then 1 / ((p : ℝ) - affineSieveRootCount Finset.univ A B p) else 0

/-- Products from an assignment in the reduced coordinates agree with
the full assignment in those coordinates, while the hit coordinate
has empty product and hence logarithm zero. -/
private theorem hit_other_assignment_sample {ι : Type*} [DecidableEq ι]
    {V : Finset ℕ} (m : ι) (R : ℕ) (a : ↥V → {i // i ≠ m}) :
    (fun i ↦ Real.log (primeAssignmentTuple (fun p : ↥V ↦
      (some (a p).val).getD m) i) / Real.log R) =
      maynardHitExtend m (fun i ↦ Real.log (primeAssignmentTuple a i) / Real.log R) := by
  funext i
  by_cases hi : i ≠ m
  · rw [maynardHitExtend, dite_eq_left hi]
    have he : primeAssignmentTuple (fun p : ↥V ↦ (some (a p).val).getD m) i =
        primeAssignmentTuple a ⟨i, hi⟩ := by
      dsimp only [primeAssignmentTuple, Option.getD_some]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_attach, true_and]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    rw [he]
  · have he : primeAssignmentTuple (fun p : ↥V ↦ (some (a p).val).getD m) i = 1 := by
      dsimp only [primeAssignmentTuple, Option.getD_some]
      refine Finset.prod_eq_one fun p hp ↦ ?_
      have hpi := (@Finset.mem_filter _ (fun q : ↥V ↦ (a q).val = i)
        (fun _ ↦ Classical.propDecidable _) _ _).mp hp
      exact ((a p).property (hpi.2.trans (not_not.mp hi))).elim
    rw [he, maynardHitExtend, dite_eq_right hi, Nat.cast_one, Real.log_one, zero_div]

/-- Relabel the retained assignments by their coordinates different
from the prime hit, preserving the squared sampled integrals. -/
private theorem hit_other_assignment_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (m : ι) (R : ℕ) (V : Finset ℕ) :
    (∑ a ∈ Fintype.piFinset (fun p : ↥V ↦ maynardHitOtherChoices A B m p.val),
        maynardHitOtherSample R m (primeAssignmentTuple a)) =
      ∑ a ∈ maynardHitAssignments A B m V,
        maynardHitSliceIntegral m (fun i ↦
          Real.log (primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m) i) / Real.log R) ^ 2 := by
  classical
  let u (b : ↥V → {i // i ≠ m}) (p : ↥V) := some (b p).val
  apply Finset.sum_bij (fun b _ ↦ u b)
  · intro b hb
    exact Fintype.mem_piFinset.mpr fun p ↦ Finset.mem_image.mpr
      ⟨(b p).val, Finset.mem_subtype.mp (Fintype.mem_piFinset.mp hb p), rfl⟩
  · intro b _ b' _ he
    funext p
    exact Subtype.ext (Option.some.inj (congrFun he p))
  · intro a ha
    have he (p : ↥V) : ∃ i ∈ maynardHitChoices A B m p.val, some i = a p :=
      Finset.mem_image.mp (Fintype.mem_piFinset.mp ha p)
    let b (p : ↥V) : {i // i ≠ m} := ⟨(he p).choose, fun h ↦
      (Finset.mem_filter.mp (he p).choose_spec.1).2 (by rw [h])⟩
    exact ⟨b, Fintype.mem_piFinset.mpr
      (fun p ↦ Finset.mem_subtype.mpr (he p).choose_spec.1),
      funext fun p ↦ (he p).choose_spec.2⟩
  · intro a _
    dsimp only [u, maynardHitOtherSample]
    rw [hit_other_assignment_sample m R a]

/-- Express the frozen hit main term as a squarefree Euler sum over
the `k-1` coordinates different from the hit. The cutoff on the
product of the retained primes is the usual tuple product cutoff. -/
public theorem maynard_hit_frozen_euler_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (m : ι) (W R : ℕ) (hAB : ∀ i, (A i).Coprime (B i)) :
    let P₀ := (Finset.range (R + 1)).filter Nat.Prime
    let Bx := Fintype.piFinset (fun _ : {i // i ≠ m} ↦ Finset.Icc 1 R)
    maynardHitFrozenMain A B W R m =
      ∑ r ∈ Bx with (∏ i, r i) ≤ R, maynardHitOtherSample R m r *
        ∏ p ∈ P₀, squarefreeEulerWeight (maynardHitOtherAlpha A B W R m p)
          (fun i ↦ (r i).factorization p) := by
  intro P₀ Bx
  let P := maynardHitPrimeSupport (Fintype.card ι) W R
  let γ (p : ℕ) := 1 / ((p : ℝ) - affineSieveRootCount Finset.univ A B p)
  have hsub : P ⊆ P₀ := Finset.filter_subset _ _
  have hprime (p : ℕ) (hp : p ∈ P₀) := (Finset.mem_filter.mp hp).2
  have hcover (p : ℕ) (hp : p.Prime) (hpR : p ≤ R) : p ∈ P₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpR), hp⟩
  have hγ (p : ℕ) (hp : p ∈ P) : γ p ≠ 0 := by
    have hn := affine_sieve_root_count_le Finset.univ A B (hprime p (hsub hp)) (fun i _ ↦ hAB i)
    have hk : Fintype.card ι ≤ 2 * Fintype.card ι := by rw [two_mul]; exact Nat.le_add_right _ _
    have hd := (hn.trans (Finset.card_univ.trans_le hk)).trans_lt (Finset.mem_filter.mp hp).2.2
    exact one_div_ne_zero (sub_pos.mpr (Nat.cast_lt.mpr hd)).ne'
  unfold maynardHitFrozenMain
  simp only [← hit_other_assignment_sum A B m R]
  exact squarefree_euler_assignment_sum hsub hprime hcover (maynardHitOtherChoices A B m) γ hγ
    (maynardHitOtherSample R m)


/-- The frozen hit main term as a signed Euler correction sum of
shifted harmonic sums over the coordinates different from the hit. -/
public theorem maynard_hit_frozen_harmonic_sum_dim {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (m : ι) (W R : ℕ) (hAB : ∀ i, (A i).Coprime (B i)) :
    let P₀ := (Finset.range (R + 1)).filter Nat.Prime
    let τ := {i // i ≠ m}
    let Bx := Fintype.piFinset (fun _ : τ ↦ Finset.Icc 1 R)
    let D := Fintype.piFinset (fun _ : ↥P₀ ↦ Fintype.piFinset (fun _ : τ ↦ Finset.range 3))
    let s (e : ↥P₀ → τ → ℕ) (i : τ) := ∏ p : ↥P₀, p.val ^ e p i
    maynardHitFrozenMain A B W R m =
      ∑ e ∈ D, (∏ p : ↥P₀, squarefreeEulerCorrection (1 / (p.val : ℝ))
        (maynardHitOtherAlpha A B W R m p.val) (e p)) *
        ∑ b ∈ Bx with (∏ i, s e i * b i) ≤ R,
          maynardHitOtherSample R m (fun i ↦ s e i * b i) / ((∏ i, b i : ℕ) : ℝ) := by
  intro P₀ τ Bx D s
  rw [maynard_hit_frozen_euler_sum A B m W R hAB]
  exact squarefree_euler_harmonic_sum (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    (fun p hp hR ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hR), hp⟩)
    (maynardHitOtherAlpha A B W R m) (maynardHitOtherSample R m)


/-- The Euler product of the reduced harmonic convolution, with one
harmonic factor removed for each coordinate different from the hit. -/
@[expose] public noncomputable def maynardHitOtherEulerFactor {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A B : ι → ℕ) (W R : ℕ) (m : ι) : ℝ :=
  ∏ p ∈ (Finset.range (R + 1)).filter Nat.Prime,
    (1 + ∑ i : {i // i ≠ m}, maynardHitOtherAlpha A B W R m p i) *
      (1 - 1 / (p : ℝ)) ^ (Fintype.card ι - 1)

/-- The actual correction coefficients in the reduced harmonic sum
have total mass equal to the reduced Euler product. -/
public theorem maynard_hit_other_correction_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (W R : ℕ) (m : ι) :
    let P₀ := (Finset.range (R + 1)).filter Nat.Prime
    let τ := {i // i ≠ m}
    let D := Fintype.piFinset (fun _ : ↥P₀ ↦ Fintype.piFinset (fun _ : τ ↦ Finset.range 3))
    (∑ e ∈ D, ∏ p : ↥P₀, squarefreeEulerCorrection (1 / (p.val : ℝ))
      (maynardHitOtherAlpha A B W R m p.val) (e p)) = maynardHitOtherEulerFactor A B W R m := by
  intro P₀ τ D
  have hk : Fintype.card τ = Fintype.card ι - 1 :=
    (Fintype.card_subtype_compl (· = m)).trans (congrArg (Fintype.card ι - ·)
      (Fintype.card_subtype_eq m))
  rw [← Finset.prod_univ_sum, maynardHitOtherEulerFactor]
  calc
    _ = ∏ p : ↥P₀, (1 + ∑ i : τ, maynardHitOtherAlpha A B W R m p.val i) *
        (1 - 1 / (p.val : ℝ)) ^ (Fintype.card ι - 1) := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [squarefree_euler_correction_mass, hk]
    _ = _ := Finset.prod_coe_sort P₀ (fun p ↦
      (1 + ∑ i : τ, maynardHitOtherAlpha A B W R m p i) * (1 - 1 / (p : ℝ)) ^ (Fintype.card ι - 1))

/-- The omitted-coordinate Euler factor times the reduced Euler factor
is the original diagonal Euler factor. At permitted primes this is
the local identity from removing the hit root; at excluded primes it
restores the missing factor `1-1/p`. -/
public theorem maynard_hit_other_euler_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (W R : ℕ) (m : ι) (hAB : ∀ i, (A i).Coprime (B i)) :
    let P₀ := (Finset.range (R + 1)).filter Nat.Prime
    let P := maynardHitPrimeSupport (Fintype.card ι) W R
    maynardHitEulerFactor P₀ P (A m) * maynardHitOtherEulerFactor A B W R m =
      ∏ p ∈ P₀, (1 + ∑ i, maynardEulerAlpha A B W p i) *
        (1 - 1 / (p : ℝ)) ^ Fintype.card ι := by
  intro P₀ P
  let k := Fintype.card ι
  have hk : k - 1 + 1 = k := Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨m⟩)
  unfold maynardHitEulerFactor maynardHitOtherEulerFactor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  let e : ℝ := 1 - 1 / (p : ℝ)
  let ω := affineSieveRootCount Finset.univ A B p
  let d := (p : ℝ) - ω
  let φ : ℝ := affinePrimeFactor (A m) p
  let g : ℝ := (maynardHitChoices A B m p).card
  have hprime := (Finset.mem_filter.mp hp).2
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  have hshape : e ^ (k - 1) * e = e ^ k := by rw [← pow_succ, hk]
  change (if p ∈ P ∧ ¬p ∣ A m then 1 else e) *
    ((1 + ∑ i : {i // i ≠ m}, maynardHitOtherAlpha A B W R m p i) * e ^ (k - 1)) =
      (1 + ∑ i, maynardEulerAlpha A B W p i) * e ^ k
  by_cases hP : p ∈ P
  · obtain ⟨hW, hlarge⟩ := (Finset.mem_filter.mp hP).2
    have hω := affine_sieve_root_count_le Finset.univ A B hprime (fun i _ ↦ hAB i)
    have hk₂ : Fintype.card ι ≤ 2 * Fintype.card ι := by
      rw [two_mul]
      exact Nat.le_add_right _ _
    have hωp := (hω.trans (Finset.card_univ.trans_le hk₂)).trans_lt hlarge
    have hd : d ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hωp)).ne'
    have hcard : ((maynardHitOtherChoices A B m p).card : ℝ) = g := by
      dsimp only [maynardHitOtherChoices, g]
      rw [Finset.card_subtype]
      exact congrArg (fun s : Finset ι ↦ (s.card : ℝ))
        (Finset.filter_true_of_mem fun i hi h ↦
          (Finset.mem_filter.mp hi).2 (by rw [h]))
    have hP' : p ∈ maynardHitPrimeSupport (Fintype.card ι) W R := hP
    have hsum : (∑ i : {i // i ≠ m}, maynardHitOtherAlpha A B W R m p i) = g / d := by
      simp only [maynardHitOtherAlpha, hP', true_and, ← Finset.sum_filter]
      have hj : (Finset.univ : Finset {i // i ≠ m}).filter
          (fun i ↦ i ∈ maynardHitOtherChoices A B m p) = maynardHitOtherChoices A B m p := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hj, Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div]
    have hy : 1 + g / d = φ / d := by
      have hφ : φ - g = d := maynard_hit_factor_sub_card A B m hAB hprime
      calc
        _ = d / d + g / d := by rw [div_self hd]
        _ = _ := by rw [← add_div, ← hφ, sub_add_cancel]
    have hz : 1 + (∑ i, maynardEulerAlpha A B W p i) = (p : ℝ) / d := by
      rw [maynard_euler_alpha_sum A B W hprime hAB hlarge hW]
      change 1 + (ω : ℝ) / d = _
      calc
        _ = d / d + (ω : ℝ) / d := by rw [div_self hd]
        _ = _ := by rw [← add_div]; dsimp only [d]; rw [sub_add_cancel]
    rw [hsum, hy, hz]
    have he : (if p ∈ P ∧ ¬p ∣ A m then 1 else e) * (φ / d) = e * ((p : ℝ) / d) := by
      by_cases hA : p ∣ A m
      · simp only [hP, hA, φ, affinePrimeFactor, ite_true, not_true_eq_false, and_false, ite_false]
      · simp only [hP, hA, φ, affinePrimeFactor, ite_false, not_false_eq_true, and_self, ite_true,
          Nat.cast_sub hprime.one_le, Nat.cast_one, one_mul]
        dsimp only [e]
        rw [← mul_div_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hp₀]
    rw [← mul_assoc, he]
    calc
      _ = ((p : ℝ) / d) * (e ^ (k - 1) * e) := by ring
      _ = _ := by rw [hshape]
  · have hα (i : ι) : maynardEulerAlpha A B W p i = 0 := by
      rw [maynardEulerAlpha, ite_eq_right]
      exact fun h ↦ hP (Finset.mem_filter.mpr ⟨hp, h.2.1, h.1⟩)
    have hP' : p ∉ maynardHitPrimeSupport (Fintype.card ι) W R := hP
    simp only [maynardHitOtherAlpha, hP, hP', false_and, ite_false, hα, Finset.sum_const_zero,
      add_zero, one_mul]
    rw [mul_comm, hshape]


end PseudoPrime.AnalyticNumberTheory.AGP
