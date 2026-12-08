/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveHitRows
public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveDiagonal
public import PseudoPrime.NumberTheory.PrimeProducts
import PseudoPrime.AnalyticNumberTheory.AGP.LarsenSmoothPrimes
import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveEulerBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogHarmonicMesh

/-! # Euler convolution over the remaining prime-hit coordinates -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The local exponent vector at a prime used by an assignment is the
unit vector of its assigned coordinate. Squarefreeness of the product
ensures that the nonzero exponent is one. -/
private theorem assignment_factorization_unit {τ : Type*} [DecidableEq τ] {V : Finset ℕ}
    (hV : ∀ p ∈ V, p.Prime) (a : ↥V → τ) (p : ↥V)
    (hs : ∀ i, Squarefree (primeAssignmentTuple a i)) :
    (fun i ↦ (primeAssignmentTuple a i).factorization p.val) = fun i ↦
      if i = a p then 1 else 0 := by
  funext i
  have hp := hV p.val p.property
  by_cases hi : i = a p
  · have hm : p.val ∈ (primeAssignmentTuple a i).primeFactors :=
      (prime_assignment_mem_factors a hV).mpr ⟨p.property, hi.symm⟩
    rw [ite_eq_left hi,
      Nat.factorization_eq_one_of_squarefree (hs i) hp (Nat.dvd_of_mem_primeFactors hm)]
  · have hm : p.val ∉ (primeAssignmentTuple a i).primeFactors := by
      intro h
      obtain ⟨hp', h'⟩ := (prime_assignment_mem_factors a hV).mp h
      exact hi h'.symm
    rw [ite_eq_right hi]
    exact
      Finsupp.notMem_support_iff.mp
        (show p.val ∉ (primeAssignmentTuple a i).factorization.support from hm)

/-- A sum indexed by prime subsets and coordinate assignments equals
the squarefree Euler sum on a positive tuple box. The local weights
are constant on each permitted coordinate set, and vanish outside it. -/
public theorem squarefree_euler_assignment_sum {τ : Type*} [Fintype τ] [DecidableEq τ]
    {P₀ P : Finset ℕ} (hsub : P ⊆ P₀) (hP₀ : ∀ p ∈ P₀, p.Prime) {R : ℕ}
    (hcover : ∀ p, p.Prime → p ≤ R → p ∈ P₀) (J : ℕ → Finset τ) (γ : ℕ → ℝ) (hγ : ∀ p ∈ P, γ p ≠ 0)
    (f : (τ → ℕ) → ℝ) :
    let Bx := Fintype.piFinset (fun _ : τ ↦ Finset.Icc 1 R)
    let α (p : ℕ) (i : τ) := if p ∈ P ∧ i ∈ J p then γ p else 0
    (∑ V ∈ P.powerset with (∏ p ∈ V, p) ≤ R,
        (∏ p ∈ V, γ p) *
          ∑ a ∈ Fintype.piFinset (fun p : ↥V ↦ J p.val), f (primeAssignmentTuple a)) =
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
    exact
      NumberTheory.PrimeProducts.squarefree_prime_product_primeFactors v.1
        (fun p hp ↦ hP₀ p (hsub (hV hp)))
  have he (v : Sigma (fun V : Finset ℕ ↦ ↥V → τ)) (hv : v ∈ S) : W (t v) = ∏ p ∈ v.1, γ p := by
    have hV := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hv).1).1
    have hj := (Finset.mem_sigma.mp hv).2
    have hprime (p : ℕ) (hp : p ∈ v.1) := hP₀ p (hsub (hV hp))
    have hs (i : τ) : Squarefree (primeAssignmentTuple v.2 i) :=
      (hdata v hv).1.squarefree_of_dvd (Finset.dvd_prod_of_mem (t v) (Finset.mem_univ i))
    dsimp only [W]
    rw [←
      Finset.prod_subset (hV.trans hsub)
        (fun p _ hp ↦
          euler_weight_eq_one_off (fun i ↦ (hpos v hv i).ne') (fun h ↦ hp ((hdata v hv).2 ▸ h)) _)]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [assignment_factorization_unit hprime v.2 ⟨p, hp⟩ hs, squarefree_euler_weight_unit]
    exact ite_eq_left ⟨hV hp, Fintype.mem_piFinset.mp hj ⟨p, hp⟩⟩
  have hmaps (v : Sigma (fun V : Finset ℕ ↦ ↥V → τ)) (hv : v ∈ S) : t v ∈ T' := by
    have hVr := Finset.mem_filter.mp (Finset.mem_sigma.mp hv).1
    have hprod : (∏ i, t v i) ≤ R := (prime_assignment_prod v.2).trans_le hVr.2
    refine
      Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr (fun i ↦ Finset.mem_Icc.mpr ⟨hpos v hv i, ?_⟩), hprod⟩,
          ?_⟩
    · exact
        (Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ hpos v hv i)
              (Finset.dvd_prod_of_mem (t v) (Finset.mem_univ i))).trans
          hprod
    · rw [he v hv]
      exact Finset.prod_ne_zero_iff.mpr fun p hp ↦ hγ p (Finset.mem_powerset.mp hVr.1 hp)
  have hbij : (∑ v ∈ S, f (t v) * ∏ p ∈ v.1, γ p) = ∑ r ∈ T', f r * W r := by
    apply Finset.sum_bij (fun v _ ↦ t v) hmaps
    · rintro ⟨V, a⟩ ha ⟨V', a'⟩ ha' h
      have hVa : V = V' :=
        ((hdata ⟨V, a⟩ ha).2).symm.trans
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
      refine
        ⟨⟨V, a⟩,
          Finset.mem_sigma.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun p hp ↦ (ha' ⟨p, hp⟩).1), ?_⟩,
              Fintype.mem_piFinset.mpr (fun p ↦ (ha' p).2)⟩,
          he⟩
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
@[expose]
public noncomputable def maynardHitOtherChoices {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (m : ι) (p : ℕ) : Finset { i // i ≠ m } :=
  (maynardHitChoices A B m p).subtype (fun i ↦ i ≠ m)

/-- Restore the hit coordinate at zero before taking a unit slice.
The input has coordinates indexed by the complement of the hit. -/
@[expose]
public def maynardHitExtend {ι : Type*} [DecidableEq ι] (m : ι) (x : { i // i ≠ m } → ℝ) (i : ι) :
    ℝ :=
  if hi : i ≠ m then x ⟨i, hi⟩ else 0

/-- The squared unit slice on the coordinates other than the hit. -/
@[expose]
public noncomputable def maynardHitOtherProfile {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι)
    (x : { i // i ≠ m } → ℝ) : ℝ :=
  maynardHitSliceIntegral m (maynardHitExtend m x) ^ 2

/-- The squared unit hit slice evaluated on the logarithms of a tuple
in the remaining coordinates. -/
@[expose]
public noncomputable def maynardHitOtherSample {ι : Type*} [Fintype ι] [DecidableEq ι] (R : ℕ)
    (m : ι) (r : { i // i ≠ m } → ℕ) : ℝ :=
  maynardHitOtherProfile m (fun i ↦ Real.log (r i) / Real.log R)

/-- The local coefficient in the reduced squarefree Euler sum is the
inverse retained denominator on an allowed choice, and zero elsewhere. -/
@[expose]
public noncomputable def maynardHitOtherAlpha {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W R : ℕ) (m : ι) (p : ℕ) (i : { i // i ≠ m }) : ℝ :=
  if p ∈ maynardHitPrimeSupport (Fintype.card ι) W R ∧ i ∈ maynardHitOtherChoices A B m p then
    1 / ((p : ℝ) - affineSieveRootCount Finset.univ A B p)
  else 0

/-- Products from an assignment in the reduced coordinates agree with
the full assignment in those coordinates, while the hit coordinate
has empty product and hence logarithm zero. -/
private theorem hit_other_assignment_sample {ι : Type*} [DecidableEq ι] {V : Finset ℕ} (m : ι)
    (R : ℕ) (a : ↥V → { i // i ≠ m }) :
    (fun i ↦
        Real.log (primeAssignmentTuple (fun p : ↥V ↦ (some (a p).val).getD m) i) / Real.log R) =
      maynardHitExtend m (fun i ↦ Real.log (primeAssignmentTuple a i) / Real.log R) := by
  funext i
  by_cases hi : i ≠ m
  · rw [maynardHitExtend, dite_eq_left hi]
    have he :
      primeAssignmentTuple (fun p : ↥V ↦ (some (a p).val).getD m) i =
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
      have hpi :=
        (@Finset.mem_filter _ (fun q : ↥V ↦ (a q).val = i) (fun _ ↦ Classical.propDecidable _) _
              _).mp
          hp
      exact ((a p).property (hpi.2.trans (not_not.mp hi))).elim
    rw [he, maynardHitExtend, dite_eq_right hi, Nat.cast_one, Real.log_one, zero_div]

/-- Relabel the retained assignments by their coordinates different
from the prime hit, preserving the squared sampled integrals. -/
private theorem hit_other_assignment_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (m : ι) (R : ℕ) (V : Finset ℕ) :
    (∑ a ∈ Fintype.piFinset (fun p : ↥V ↦ maynardHitOtherChoices A B m p.val),
        maynardHitOtherSample R m (primeAssignmentTuple a)) =
      ∑ a ∈ maynardHitAssignments A B m V,
        maynardHitSliceIntegral m
            (fun i ↦ Real.log (primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m) i) / Real.log R) ^
          2 := by
  classical
  let u (b : ↥V → { i // i ≠ m }) (p : ↥V) := some (b p).val
  apply Finset.sum_bij (fun b _ ↦ u b)
  · intro b hb
    exact
      Fintype.mem_piFinset.mpr fun p ↦
        Finset.mem_image.mpr ⟨(b p).val, Finset.mem_subtype.mp (Fintype.mem_piFinset.mp hb p), rfl⟩
  · intro b _ b' _ he
    funext p
    exact Subtype.ext (Option.some.inj (congrFun he p))
  · intro a ha
    have he (p : ↥V) : ∃ i ∈ maynardHitChoices A B m p.val, some i = a p :=
      Finset.mem_image.mp (Fintype.mem_piFinset.mp ha p)
    let b (p : ↥V) : { i // i ≠ m } :=
      ⟨(he p).choose, fun h ↦ (Finset.mem_filter.mp (he p).choose_spec.1).2 (by rw [h])⟩
    exact
      ⟨b, Fintype.mem_piFinset.mpr (fun p ↦ Finset.mem_subtype.mpr (he p).choose_spec.1),
        funext fun p ↦ (he p).choose_spec.2⟩
  · intro a _
    dsimp only [u, maynardHitOtherSample, maynardHitOtherProfile]
    rw [hit_other_assignment_sample m R a]

/-- Express the frozen hit main term as a squarefree Euler sum over
the `k-1` coordinates different from the hit. The cutoff on the
product of the retained primes is the usual tuple product cutoff. -/
public theorem maynard_hit_frozen_euler_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (m : ι) (W R : ℕ) (hAB : ∀ i, (A i).Coprime (B i)) :
    let P₀ := (Finset.range (R + 1)).filter Nat.Prime
    let Bx := Fintype.piFinset (fun _ : { i // i ≠ m } ↦ Finset.Icc 1 R)
    maynardHitFrozenMain A B W R m =
      ∑ r ∈ Bx with (∏ i, r i) ≤ R,
        maynardHitOtherSample R m r *
          ∏ p ∈ P₀,
            squarefreeEulerWeight (maynardHitOtherAlpha A B W R m p)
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
    have hk : Fintype.card ι ≤ 2 * Fintype.card ι := by
      rw [two_mul]; exact Nat.le_add_right _ _
    have hd := (hn.trans (Finset.card_univ.trans_le hk)).trans_lt (Finset.mem_filter.mp hp).2.2
    exact one_div_ne_zero (sub_pos.mpr (Nat.cast_lt.mpr hd)).ne'
  unfold maynardHitFrozenMain
  simp only [← hit_other_assignment_sum A B m R]
  exact
    squarefree_euler_assignment_sum hsub hprime hcover (maynardHitOtherChoices A B m) γ hγ
      (maynardHitOtherSample R m)

/-- The frozen hit main term as a signed Euler correction sum of
shifted harmonic sums over the coordinates different from the hit. -/
public theorem maynard_hit_frozen_harmonic_sum_dim {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (m : ι) (W R : ℕ) (hAB : ∀ i, (A i).Coprime (B i)) :
    let P₀ := (Finset.range (R + 1)).filter Nat.Prime
    let τ := { i // i ≠ m }
    let Bx := Fintype.piFinset (fun _ : τ ↦ Finset.Icc 1 R)
    let D := Fintype.piFinset (fun _ : ↥P₀ ↦ Fintype.piFinset (fun _ : τ ↦ Finset.range 3))
    let s (e : ↥P₀ → τ → ℕ) (i : τ) := ∏ p : ↥P₀, p.val ^ e p i
    maynardHitFrozenMain A B W R m =
      ∑ e ∈ D,
        (∏ p : ↥P₀,
            squarefreeEulerCorrection (1 / (p.val : ℝ)) (maynardHitOtherAlpha A B W R m p.val)
              (e p)) *
          ∑ b ∈ Bx with (∏ i, s e i * b i) ≤ R,
            maynardHitOtherSample R m (fun i ↦ s e i * b i) / ((∏ i, b i : ℕ) : ℝ) := by
  intro P₀ τ Bx D s
  rw [maynard_hit_frozen_euler_sum A B m W R hAB]
  exact
    squarefree_euler_harmonic_sum (fun p hp ↦ (Finset.mem_filter.mp hp).2)
      (fun p hp hR ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hR), hp⟩)
      (maynardHitOtherAlpha A B W R m) (maynardHitOtherSample R m)

/-- The Euler product of the reduced harmonic convolution, with one
harmonic factor removed for each coordinate different from the hit. -/
@[expose]
public noncomputable def maynardHitOtherEulerFactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (W R : ℕ) (m : ι) : ℝ :=
  ∏ p ∈ (Finset.range (R + 1)).filter Nat.Prime,
    (1 + ∑ i : { i // i ≠ m }, maynardHitOtherAlpha A B W R m p i) *
      (1 - 1 / (p : ℝ)) ^ (Fintype.card ι - 1)

/-- The actual correction coefficients in the reduced harmonic sum
have total mass equal to the reduced Euler product. -/
public theorem maynard_hit_other_correction_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (W R : ℕ) (m : ι) :
    let P₀ := (Finset.range (R + 1)).filter Nat.Prime
    let τ := { i // i ≠ m }
    let D := Fintype.piFinset (fun _ : ↥P₀ ↦ Fintype.piFinset (fun _ : τ ↦ Finset.range 3))
    (∑ e ∈ D,
        ∏ p : ↥P₀,
          squarefreeEulerCorrection (1 / (p.val : ℝ)) (maynardHitOtherAlpha A B W R m p.val)
            (e p)) =
      maynardHitOtherEulerFactor A B W R m := by
  intro P₀ τ D
  have hk : Fintype.card τ = Fintype.card ι - 1 :=
    (Fintype.card_subtype_compl (· = m)).trans
      (congrArg (Fintype.card ι - ·) (Fintype.card_subtype_eq m))
  rw [← Finset.prod_univ_sum, maynardHitOtherEulerFactor]
  calc
    _ =
        ∏ p : ↥P₀,
          (1 + ∑ i : τ, maynardHitOtherAlpha A B W R m p.val i) *
            (1 - 1 / (p.val : ℝ)) ^ (Fintype.card ι - 1) :=
      by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [squarefree_euler_correction_mass, hk]
    _ = _ :=
      Finset.prod_coe_sort P₀
        (fun p ↦
          (1 + ∑ i : τ, maynardHitOtherAlpha A B W R m p i) *
            (1 - 1 / (p : ℝ)) ^ (Fintype.card ι - 1))

/-- The omitted-coordinate Euler factor times the reduced Euler factor
is the original diagonal Euler factor. At permitted primes this is
the local identity from removing the hit root; at excluded primes it
restores the missing factor `1-1/p`. -/
public theorem maynard_hit_other_euler_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W R : ℕ) (m : ι) (hAB : ∀ i, (A i).Coprime (B i)) :
    let P₀ := (Finset.range (R + 1)).filter Nat.Prime
    let P := maynardHitPrimeSupport (Fintype.card ι) W R
    maynardHitEulerFactor P₀ P (A m) * maynardHitOtherEulerFactor A B W R m =
      ∏ p ∈ P₀, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ Fintype.card ι := by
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
  change
    (if p ∈ P ∧ ¬p ∣ A m then 1 else e) *
        ((1 + ∑ i : { i // i ≠ m }, maynardHitOtherAlpha A B W R m p i) * e ^ (k - 1)) =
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
      exact
        congrArg (fun s : Finset ι ↦ (s.card : ℝ))
          (Finset.filter_true_of_mem fun i hi h ↦ (Finset.mem_filter.mp hi).2 (by rw [h]))
    have hP' : p ∈ maynardHitPrimeSupport (Fintype.card ι) W R := hP
    have hsum : (∑ i : { i // i ≠ m }, maynardHitOtherAlpha A B W R m p i) = g / d := by
      simp only [maynardHitOtherAlpha, hP', true_and, ← Finset.sum_filter]
      have hj :
        (Finset.univ : Finset { i // i ≠ m }).filter (fun i ↦ i ∈ maynardHitOtherChoices A B m p) =
          maynardHitOtherChoices A B m p := by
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
        _ = _ := by
          rw [← add_div]; dsimp only [d]; rw [sub_add_cancel]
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

/-- Inserting a zero at the omitted coordinate preserves nonnegativity. -/
private theorem hit_extend_nonneg {ι : Type*} [DecidableEq ι] {m : ι} {x : { i // i ≠ m } → ℝ}
    (hx : 0 ≤ x) : 0 ≤ maynardHitExtend m x := by
  intro i
  unfold maynardHitExtend
  split
  · exact hx _
  · exact le_rfl

/-- Inserting the omitted coordinate cannot increase sup-norm distances. -/
private theorem hit_extend_norm_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι)
    (x y : { i // i ≠ m } → ℝ) : ‖maynardHitExtend m x - maynardHitExtend m y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  change ‖maynardHitExtend m x i - maynardHitExtend m y i‖ ≤ ‖x - y‖
  by_cases hi : i ≠ m
  · rw [maynardHitExtend, dite_eq_left hi, maynardHitExtend, dite_eq_left hi]
    have h :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mp (le_refl ‖x - y‖)
        (⟨i, hi⟩ : { j // j ≠ m })
    exact h
  · rw [maynardHitExtend, dite_eq_right hi, maynardHitExtend, dite_eq_right hi, sub_self, norm_zero]
    exact norm_nonneg _

/-- The squared slice is bounded by one on the nonnegative orthant. -/
public theorem maynard_hit_other_profile_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι)
    {x : { i // i ≠ m } → ℝ} (hx : 0 ≤ x) : |maynardHitOtherProfile m x| ≤ 1 := by
  rw [maynardHitOtherProfile, abs_pow, ← one_pow 2]
  exact pow_le_pow_left₀ (abs_nonneg _) (maynard_hit_slice_abs_le m (hit_extend_nonneg hx)) _

/-- The squared slice is Lipschitz on the nonnegative orthant, with
one constant for all choices of the omitted coordinate. -/
public theorem maynard_hit_other_profile_lip {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K : NNReal, ∀ m : ι, LipschitzOnWith K (maynardHitOtherProfile m) (Set.Ici 0) := by
  obtain ⟨K, hK⟩ := maynard_hit_slice_lipschitz (ι := ι)
  refine ⟨2 * K, fun m ↦ lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  let u := maynardHitSliceIntegral m (maynardHitExtend m x)
  let v := maynardHitSliceIntegral m (maynardHitExtend m y)
  have hsum : |u + v| ≤ 2 :=
    (abs_add_le _ _).trans
      ((add_le_add (maynard_hit_slice_abs_le m (hit_extend_nonneg hx))
            (maynard_hit_slice_abs_le m (hit_extend_nonneg hy))).trans_eq
        one_add_one_eq_two)
  have hsub : |u - v| ≤ (K : ℝ) * ‖x - y‖ := by
    rw [← Real.norm_eq_abs]
    exact
      (lipschitzOnWith_iff_norm_sub_le.mp (hK m) (hit_extend_nonneg hx)
            (hit_extend_nonneg hy)).trans
        (mul_le_mul_of_nonneg_left (hit_extend_norm_sub_le m x y) K.coe_nonneg)
  change ‖u ^ 2 - v ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
  exact mul_le_mul hsum hsub (abs_nonneg _) (by norm_num only)

/-- The inserted zero leaves the total of the coordinates unchanged. -/
private theorem hit_extend_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι)
    (x : { i // i ≠ m } → ℝ) : (∑ i, maynardHitExtend m x i) = ∑ i, x i := by
  simp only [maynardHitExtend, Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine
    Finset.sum_bij (fun i _ ↦ (⟨i.val, (Finset.mem_filter.mp i.property).2⟩ : { i // i ≠ m }))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ j _ h ↦ Subtype.ext (congrArg (fun z : { i // i ≠ m } ↦ z.val) h)) ?_ (fun _ _ ↦ rfl)
  exact fun i _ ↦
    ⟨⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩, Finset.mem_univ _, rfl⟩

/-- The squared slice is zero when the retained coordinates already
reach the total simplex cutoff. -/
public theorem maynard_hit_other_profile_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι)
    {x : { i // i ≠ m } → ℝ} (hx : 1 ≤ ∑ i, x i) : maynardHitOtherProfile m x = 0 := by
  suffices h : maynardHitSliceIntegral m (maynardHitExtend m x) = 0 by
    rw [maynardHitOtherProfile, h, zero_pow (by decide : 2 ≠ 0)]
  unfold maynardHitSliceIntegral
  refine
    (intervalIntegral.integral_congr (g := fun _ ↦ 0) ?_).trans (intervalIntegral.integral_zero)
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  have ht' : 1 ≤ ∑ i, (maynardHitExtend m x i + if m = i then t else 0) := by
    rw [Finset.sum_add_distrib, hit_extend_sum]
    exact
      hx.trans
        (le_add_of_nonneg_right
          (Finset.sum_nonneg fun i _ ↦ by
            split
            · exact ht.1
            · exact le_rfl))
  change maynardProfile (fun i ↦ maynardHitExtend m x i + if m = i then t else 0) = 0
  rw [maynardProfile, maynard_cutoff_zero ht', zero_mul]

/-- The integral of the squared hit slice over the remaining unit cube. -/
@[expose]
public noncomputable def maynardHitOtherIntegral {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι) :
    ℝ :=
  ∫ x in (Set.Icc 0 1 : Set ({ i // i ≠ m } → ℝ)), maynardHitOtherProfile m x

/-- The reduced sample is zero at and above the product cutoff for
tuples of positive integers. -/
public theorem maynard_hit_other_sample_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℕ}
    (hR : 1 < R) (m : ι) {r : { i // i ≠ m } → ℕ} (hr : ∀ i, 0 < r i) (hprod : R ≤ ∏ i, r i) :
    maynardHitOtherSample R m r = 0 := by
  change maynardHitOtherProfile m (fun i ↦ Real.log (r i) / Real.log R) = 0
  apply maynard_hit_other_profile_zero
  rw [← Finset.sum_div, ← Real.log_prod (fun i _ ↦ (Nat.cast_ne_zero.mpr (hr i).ne')), ←
    Nat.cast_prod, le_div_iff₀ (Real.log_pos (Nat.one_lt_cast.mpr hR)), one_mul]
  exact Real.log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans hR)) (Nat.cast_le.mpr hprod)

/-- Compare the unshifted harmonic sum of the squared hit slice with
its integral on the remaining cube. The bound is uniform in the hit. -/
public theorem maynard_hit_base_integral {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K : NNReal,
      ∀ (m : ι) {R : ℕ},
        1 < R →
          let τ := { i // i ≠ m }
          let δ := 1 / Real.log (R : ℝ)
          |(∑ r ∈ Fintype.piFinset (fun _ : τ ↦ Finset.Icc 1 R),
                    maynardHitOtherSample R m r / ((∏ i, r i : ℕ) : ℝ)) /
                  (Real.log R) ^ Fintype.card τ -
                maynardHitOtherIntegral m| ≤
            (1 + δ) ^ Fintype.card τ - 1 + (K : ℝ) * δ := by
  obtain ⟨K, hK⟩ := maynard_hit_other_profile_lip (ι := ι)
  refine ⟨K, ?_⟩
  intro m R hR τ δ
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (zero_lt_one.trans hR).ne'
  have hN : 0 < N := Nat.lt_of_succ_lt_succ hR
  let D (n : ℕ) := Fintype.piFinset (fun _ : τ ↦ Finset.Icc 1 n)
  have he :
    (∑ r ∈ D N, maynardHitOtherSample (N + 1) m r / ((∏ i, r i : ℕ) : ℝ)) =
      ∑ r ∈ D (N + 1), maynardHitOtherSample (N + 1) m r / ((∏ i, r i : ℕ) : ℝ) := by
    refine Finset.sum_subset (fun r hr ↦ Fintype.mem_piFinset.mpr fun i ↦ ?_) ?_
    · obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hr i)
      exact Finset.mem_Icc.mpr ⟨ha, hb.trans (Nat.le_succ _)⟩
    · intro r hr hn
      have hi (i : τ) := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hr i)
      have hp (i : τ) : 0 < r i := (hi i).1
      obtain ⟨i, hi'⟩ : ∃ i, ¬r i ≤ N := by
        refine not_forall.mp fun h ↦ hn (Fintype.mem_piFinset.mpr fun i ↦ ?_)
        exact Finset.mem_Icc.mpr ⟨(hi i).1, h i⟩
      have hprod := Finset.single_le_prod (f := r) (a := i) (fun j _ ↦ (hi j).1) (Finset.mem_univ i)
      rw [maynard_hit_other_sample_zero hR m hp ((Nat.lt_of_not_ge hi').trans_le hprod), zero_div]
  rw [← he]
  exact
    Arithmetic.log_harmonic_box_integral hN ((hK m).mono fun _ hx ↦ hx.1)
      (fun x hx ↦ maynard_hit_other_profile_abs_le m hx.1)

/-- Shifting a positive integer tuple changes the sample by at most
the sum of the logarithms of the coordinate shifts times a uniform
Lipschitz constant divided by the sieve logarithm. -/
public theorem maynard_hit_other_shift_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K : NNReal,
      ∀ (m : ι) {R : ℕ},
        1 < R →
          ∀ (b d : { i // i ≠ m } → ℕ),
            (∀ i, 0 < b i) →
              (∀ i, 0 < d i) →
              |maynardHitOtherSample R m (fun i ↦ d i * b i) - maynardHitOtherSample R m b| ≤
                (K : ℝ) / Real.log R * ∑ i, Real.log (d i) := by
  obtain ⟨K, hK⟩ := maynard_hit_other_profile_lip (ι := ι)
  refine ⟨K, fun m R hR b d hb hd ↦ ?_⟩
  let x (i : { i // i ≠ m }) := Real.log (d i * b i : ℕ) / Real.log R
  let y (i : { i // i ≠ m }) := Real.log (b i) / Real.log R
  have hlog := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have hx : 0 ≤ x := fun i ↦ div_nonneg (Real.log_natCast_nonneg _) hlog.le
  have hy : 0 ≤ y := fun i ↦ div_nonneg (Real.log_natCast_nonneg _) hlog.le
  have hsum : 0 ≤ ∑ i, Real.log (d i) := Finset.sum_nonneg fun i _ ↦ Real.log_natCast_nonneg _
  have hdist : ‖x - y‖ ≤ (∑ i, Real.log (d i)) / Real.log R := by
    refine (pi_norm_le_iff_of_nonneg (div_nonneg hsum hlog.le)).mpr fun i ↦ ?_
    change ‖x i - y i‖ ≤ _
    have he : x i - y i = Real.log (d i) / Real.log R := by
      dsimp only [x, y]
      rw [Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.mpr (hd i).ne') (Nat.cast_ne_zero.mpr (hb i).ne'), add_div,
        add_sub_cancel_right]
    rw [he, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_natCast_nonneg _) hlog.le)]
    exact
      div_le_div_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ Real.log_natCast_nonneg (d j)) (Finset.mem_univ i)) hlog.le
  change |maynardHitOtherProfile m x - maynardHitOtherProfile m y| ≤ _
  rw [← Real.norm_eq_abs, div_mul_eq_mul_div, mul_div_assoc]
  exact
    (lipschitzOnWith_iff_norm_sub_le.mp (hK m) hx hy).trans
      (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)

/-- The frozen main term differs from the reduced Euler factor times
the unshifted harmonic sum by a signed-correction first moment bound. -/
public theorem maynard_hit_harmonic_error_dim {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K : NNReal,
      ∀ (A B : ι → ℕ) (m : ι) (W : ℕ) {R : ℕ},
        1 < R →
          (∀ i, (A i).Coprime (B i)) →
            let P := (Finset.range (R + 1)).filter Nat.Prime
            let τ := { i // i ≠ m }
            let Bx := Fintype.piFinset (fun _ : τ ↦ Finset.Icc 1 R)
            let D := Fintype.piFinset (fun _ : ↥P ↦ Fintype.piFinset (fun _ : τ ↦ Finset.range 3))
            let c (e : ↥P → τ → ℕ) :=
              ∏ p : ↥P,
                squarefreeEulerCorrection (1 / (p.val : ℝ)) (maynardHitOtherAlpha A B W R m p.val)
                  (e p)
            let s (e : ↥P → τ → ℕ) (i : τ) := ∏ p : ↥P, p.val ^ e p i
            |maynardHitFrozenMain A B W R m -
                  maynardHitOtherEulerFactor A B W R m *
                    (∑ b ∈ Bx, maynardHitOtherSample R m b / ((∏ i, b i : ℕ) : ℝ))| ≤
              ((K : ℝ) / Real.log R * ∑ e ∈ D, |c e| * ∑ i, Real.log (s e i)) *
                ∑ b ∈ Bx, (1 : ℝ) / ((∏ i, b i : ℕ) : ℝ) := by
  obtain ⟨K, hK⟩ := maynard_hit_other_shift_le (ι := ι)
  refine ⟨K, ?_⟩
  intro A B m W R hR hAB P τ Bx D c s
  let q (b : τ → ℕ) := ((∏ i, b i : ℕ) : ℝ)
  let f (b : τ → ℕ) := maynardHitOtherSample R m b
  have hb (b : τ → ℕ) (h : b ∈ Bx) (i : τ) : 0 < b i :=
    (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h i)).1
  have hs (e : ↥P → τ → ℕ) (i : τ) : 0 < s e i :=
    Finset.prod_pos fun p _ ↦ pow_pos (Finset.mem_filter.mp p.property).2.pos _
  have hunfilter (e : ↥P → τ → ℕ) :
    (∑ b ∈ Bx with (∏ i, s e i * b i) ≤ R, f (fun i ↦ s e i * b i) / q b) =
      ∑ b ∈ Bx, f (fun i ↦ s e i * b i) / q b := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun b h hn ↦ ?_
    have hp : R ≤ ∏ i, s e i * b i :=
      (Nat.lt_of_not_ge fun he ↦ hn (Finset.mem_filter.mpr ⟨h, he⟩)).le
    dsimp only [f]
    rw [maynard_hit_other_sample_zero hR m (fun i ↦ Nat.mul_pos (hs e i) (hb b h i)) hp, zero_div]
  have hmain := maynard_hit_frozen_harmonic_sum_dim A B m W R hAB
  change
    maynardHitFrozenMain A B W R m =
      ∑ e ∈ D, c e * ∑ b ∈ Bx with (∏ i, s e i * b i) ≤ R, f (fun i ↦ s e i * b i) / q b at hmain
  have hmass : ∑ e ∈ D, c e = maynardHitOtherEulerFactor A B W R m :=
    maynard_hit_other_correction_mass A B W R m
  change
    |maynardHitFrozenMain A B W R m -
          maynardHitOtherEulerFactor A B W R m * (∑ b ∈ Bx, f b / q b)| ≤
      _
  rw [hmain, ← hmass, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc :
    (K : ℝ) / Real.log R * (∑ e ∈ D, |c e| * ∑ i, Real.log (s e i)) =
      ∑ e ∈ D, (K : ℝ) / Real.log R * (|c e| * ∑ i, Real.log (s e i)) :=
    Finset.mul_sum ..
  rw [hc, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [hunfilter, ← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
  simp only [← sub_div]
  have h :
    |∑ b ∈ Bx, (f (fun i ↦ s e i * b i) - f b) / q b| ≤
      ∑ b ∈ Bx, ((K : ℝ) / Real.log R * ∑ i, Real.log (s e i)) / q b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb' ↦ ?_)
    have hq : 0 ≤ q b := Nat.cast_nonneg _
    rw [abs_div, abs_of_nonneg hq]
    exact div_le_div_of_nonneg_right (hK m hR b (s e) (hb b hb') (hs e)) hq
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq ?_
  let U := (K : ℝ) / Real.log R * ∑ i, Real.log (s e i)
  have heq : (∑ b ∈ Bx, U / q b) = U * ∑ b ∈ Bx, 1 / q b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ div_eq_mul_one_div _ _
  change |c e| * (∑ b ∈ Bx, U / q b) = _
  rw [heq]
  change
    |c e| * (U * ∑ b ∈ Bx, 1 / q b) =
      (K : ℝ) / Real.log R * (|c e| * ∑ i, Real.log (s e i)) * ∑ b ∈ Bx, 1 / q b
  dsimp only [U]
  ring

/-- Compare the frozen main term with the reduced Euler factor times
the cubical integral at its natural logarithmic scale. The bound
separates the shifted Euler corrections and the harmonic mesh error. -/
public theorem maynard_hit_other_integral_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K₁ K₂ : NNReal,
      ∀ (A B : ι → ℕ) (m : ι) (W : ℕ) {R : ℕ},
        1 < R →
          (∀ i, (A i).Coprime (B i)) →
            let P := (Finset.range (R + 1)).filter Nat.Prime
            let τ := { i // i ≠ m }
            let Bx := Fintype.piFinset (fun _ : τ ↦ Finset.Icc 1 R)
            let D := Fintype.piFinset (fun _ : ↥P ↦ Fintype.piFinset (fun _ : τ ↦ Finset.range 3))
            let c (e : ↥P → τ → ℕ) :=
              ∏ p : ↥P,
                squarefreeEulerCorrection (1 / (p.val : ℝ)) (maynardHitOtherAlpha A B W R m p.val)
                  (e p)
            let s (e : ↥P → τ → ℕ) (i : τ) := ∏ p : ↥P, p.val ^ e p i
            let L := Real.log (R : ℝ)
            let J := maynardHitOtherEulerFactor A B W R m
            |maynardHitFrozenMain A B W R m / L ^ Fintype.card τ - J * maynardHitOtherIntegral m| ≤
              ((K₁ : ℝ) / L * ∑ e ∈ D, |c e| * ∑ i, Real.log (s e i)) *
                    (∑ b ∈ Bx, (1 : ℝ) / ((∏ i, b i : ℕ) : ℝ)) /
                  L ^ Fintype.card τ +
                |J| * ((1 + 1 / L) ^ Fintype.card τ - 1 + (K₂ : ℝ) * (1 / L)) := by
  obtain ⟨K₁, h₁⟩ := maynard_hit_harmonic_error_dim (ι := ι)
  obtain ⟨K₂, h₂⟩ := maynard_hit_base_integral (ι := ι)
  refine ⟨K₁, K₂, ?_⟩
  intro A B m W R hR hAB P τ Bx D c s L J
  let F := maynardHitFrozenMain A B W R m
  let H := ∑ b ∈ Bx, maynardHitOtherSample R m b / ((∏ i, b i : ℕ) : ℝ)
  let I := maynardHitOtherIntegral m
  let Q := L ^ Fintype.card τ
  have hQ : 0 ≤ Q := pow_nonneg (Real.log_natCast_nonneg _) _
  have hF := div_le_div_of_nonneg_right (h₁ A B m W hR hAB) hQ
  have hH := mul_le_mul_of_nonneg_left (h₂ m hR) (abs_nonneg J)
  change |F / Q - J * I| ≤ _
  refine (abs_sub_le (F / Q) (J * (H / Q)) (J * I)).trans (add_le_add ?_ ?_)
  · rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_nonneg hQ]
    exact hF
  · rw [← mul_sub, abs_mul]
    exact hH

/-- Every reduced coefficient is bounded by twice the prime reciprocal:
it agrees with the diagonal coefficient on a retained coordinate. -/
public theorem maynard_hit_other_alpha_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W R : ℕ) (m : ι) {p : ℕ} (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i)) (i : { i // i ≠ m }) :
    0 ≤ maynardHitOtherAlpha A B W R m p i ∧
      maynardHitOtherAlpha A B W R m p i ≤ 2 * (1 / (p : ℝ)) := by
  unfold maynardHitOtherAlpha
  split
  · rename_i h
    obtain ⟨hW, hlarge⟩ := (Finset.mem_filter.mp h.1).2
    have hi := (Finset.mem_filter.mp (Finset.mem_subtype.mp h.2)).1
    have he := maynard_euler_alpha_bounds A B W hp hAB i.val
    rwa [maynardEulerAlpha, ite_eq_left ⟨hlarge, hW, hi⟩] at he
  · exact ⟨le_rfl, mul_nonneg zero_le_two (one_div_nonneg.mpr (Nat.cast_nonneg _))⟩

/-- At a generic prime in the Euler product all coordinates other
than the hit are retained, and their local coefficients agree with
the full diagonal coefficients. -/
public theorem maynard_hit_other_alpha_good {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W R : ℕ) (m : ι) {p : ℕ} (hp : p.Prime) (hpR : p ≤ R) (hAB : ∀ i, (A i).Coprime (B i))
    (hlarge : 2 * Fintype.card ι < p) (hW : W.Coprime p)
    (hbad : ¬p ∣ affineRootBadProduct Finset.univ A B) (i : { i // i ≠ m }) :
    maynardHitOtherAlpha A B W R m p i = maynardEulerAlpha A B W p i.val := by
  have hω := affine_root_count_of_not_dvd Finset.univ A B hp (fun i _ ↦ hAB i) hbad
  have hJ : sievePrimeChoices Finset.univ A B p = Finset.univ := by
    apply (Finset.card_eq_iff_eq_univ _).mp
    rw [sieve_prime_choices_card Finset.univ A B hp (fun j _ ↦ hAB j), hω, Finset.card_univ]
  have hi : i.val ∈ sievePrimeChoices Finset.univ A B p := hJ.symm ▸ Finset.mem_univ _
  have hn : primeHitAllowed A B m p i.val := by
    intro h
    have hd : p ∣ Nat.dist (A i.val * B m) (A m * B i.val) := by
      rcases le_total (A i.val * B m) (A m * B i.val) with hle | hle
      · rw [Nat.dist_eq_sub_of_le hle]
        exact (Nat.modEq_iff_dvd' hle).mp h
      · rw [Nat.dist_eq_sub_of_le_right hle]
        exact (Nat.modEq_iff_dvd' hle).mp h.symm
    have hj :=
      Finset.dvd_prod_of_mem (fun u : ι × ι ↦ Nat.dist (A u.1 * B u.2) (A u.2 * B u.1))
        ((Finset.mem_offDiag (x := (i.val, m))).mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, i.property⟩)
    exact hbad ((hd.trans hj).trans (dvd_mul_left _ _))
  have hP : p ∈ maynardHitPrimeSupport (Fintype.card ι) W R :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpR), hp⟩, hW, hlarge⟩
  have hj : i ∈ maynardHitOtherChoices A B m p :=
    Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hi, hn⟩)
  rw [maynardHitOtherAlpha, ite_eq_left ⟨hP, hj⟩, maynardEulerAlpha, ite_eq_left ⟨hlarge, hW, hi⟩]

/-- At primes where the roots are distinct, the linear correction
of the reduced profile agrees with that of the diagonal profile. -/
private theorem hit_other_linear_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ) (W R : ℕ)
    (m : ι) {p : ℕ} (hp : p.Prime) (hpR : p ≤ R) (hAB : ∀ i, (A i).Coprime (B i))
    (hlarge : 2 * Fintype.card ι < p) (hW : W.Coprime p)
    (hbad : ¬p ∣ affineRootBadProduct Finset.univ A B) (i : { i // i ≠ m }) :
    |squarefreeEulerCorrection (1 / (p : ℝ)) (maynardHitOtherAlpha A B W R m p)
          (fun j ↦ if j = i then 1 else 0)| ≤
      (1 + 2 * (Fintype.card ι : ℝ)) * (1 / (p : ℝ)) ^ 2 := by
  rw [squarefree_euler_correction_linear,
    maynard_hit_other_alpha_good A B W R m hp hpR hAB hlarge hW hbad, ←
    squarefree_euler_correction_linear (i := i.val), one_div_pow, mul_one_div]
  exact
    (maynard_euler_linear_good_le A B W hp hAB hlarge hW hbad i.val).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (pow_nonneg (Nat.cast_nonneg _) _))

/-- Bound the reduced Euler factor and the absolute logarithmic
moment of the shifts, keeping one reciprocal saving at exceptional
primes and two at the other primes. -/
public theorem maynard_hit_other_euler_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (m : ι) (W R : ℕ) (hAB : ∀ i, (A i).Coprime (B i)) (E : Finset ℕ)
    (hE :
      ∀ p,
        p.Prime →
          p ∉ E →
          2 * Fintype.card ι < p ∧ W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) :
    let P := (Finset.range (R + 1)).filter Nat.Prime
    let τ := { i // i ≠ m }
    let D := Fintype.piFinset (fun _ : ↥P ↦ Fintype.piFinset (fun _ : τ ↦ Finset.range 3))
    let c (e : ↥P → τ → ℕ) :=
      ∏ p : ↥P,
        squarefreeEulerCorrection (1 / (p.val : ℝ)) (maynardHitOtherAlpha A B W R m p.val) (e p)
    let s (e : ↥P → τ → ℕ) (i : τ) := ∏ p : ↥P, p.val ^ e p i
    let k := Fintype.card ι
    let δ (p : ↥P) := 3 ^ k * (1 + 2 * (k : ℝ)) * (1 / (p.val : ℝ)) ^ (if p.val ∉ E then 2 else 1)
    |maynardHitOtherEulerFactor A B W R m| ≤ Real.exp (∑ p, δ p) ∧
      (∑ e ∈ D, |c e| * ∑ i, Real.log (s e i)) ≤
        Real.exp (∑ p, δ p) * ∑ p, (2 * k * Real.log p.val) * δ p := by
  intro P τ D c s k δ
  let V := Fintype.piFinset (fun _ : τ ↦ Finset.range 3)
  let α := maynardHitOtherAlpha A B W R m
  let C (p : ↥P) (v : τ → ℕ) := squarefreeEulerCorrection (1 / (p.val : ℝ)) (α p.val) v
  have hk : Fintype.card τ ≤ k :=
    Fintype.card_le_of_injective (fun i : τ ↦ i.val) Subtype.val_injective
  have hp (p : ↥P) : p.val.Prime := (Finset.mem_filter.mp p.property).2
  have hδ (p : ↥P) : 0 ≤ δ p :=
    mul_nonneg
      (mul_nonneg (pow_nonneg (by norm_num only) _)
        (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _))))
      (pow_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) _)
  have hvar (p : ↥P) : (∑ v ∈ V.erase 0, |C p v|) ≤ δ p := by
    have hp₀ : 0 < (p.val : ℝ) := Nat.cast_pos.mpr (hp p).pos
    have hx : 0 ≤ (1 : ℝ) / p.val := one_div_nonneg.mpr hp₀.le
    have hx' : (1 : ℝ) / p.val ≤ 1 :=
      (div_le_iff₀ hp₀).mpr
        (by
          rw [one_mul]; exact_mod_cast (hp p).one_lt.le)
    have hα := maynard_hit_other_alpha_bounds A B W R m (hp p) hAB
    refine
      squarefree_euler_variation_le hx hx' (α p.val) (fun i ↦ (hα i).1) (fun i ↦ (hα i).2) hk
        (p.val ∉ E) ?_
    intro hg i
    obtain ⟨h₁, h₂, h₃⟩ := hE p.val (hp p) hg
    exact
      hit_other_linear_le A B W R m (hp p)
        (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp p.property).1)) hAB h₁ h₂ h₃ i
  constructor
  · have h0 : (0 : τ → ℕ) ∈ V :=
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (by decide : 0 < 3)
    have hmass : ∑ e ∈ D, c e = maynardHitOtherEulerFactor A B W R m :=
      maynard_hit_other_correction_mass A B W R m
    rw [← hmass, ← Finset.prod_univ_sum (fun _ : ↥P ↦ V) C, Finset.abs_prod, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p _ ↦ abs_nonneg _) fun p _ ↦ ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.add_sum_erase V (fun v ↦ |C p v|) h0,
      show C p 0 = 1 from squarefree_euler_correction_one _ _, abs_one]
    exact (add_le_add_right (hvar p) 1).trans ((add_comm 1 (δ p)) ▸ Real.add_one_le_exp (δ p))
  · have hlog (e : ↥P → τ → ℕ) :
      (∑ i, Real.log (s e i)) = ∑ p, Real.log p.val * ∑ i, (e p i : ℝ) := by
      have hl (i : τ) : Real.log (s e i) = ∑ p : ↥P, Real.log p.val * (e p i : ℝ) := by
        dsimp only [s]
        rw [Nat.cast_prod,
          Real.log_prod (fun p _ ↦ Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp p).ne_zero))]
        simp only [Nat.cast_pow, Real.log_pow, mul_comm (Real.log _)]
      simp only [hl, Finset.mul_sum]
      exact Finset.sum_comm
    simp only [hlog]
    exact squarefree_euler_log_moment_le P α δ hk hδ hvar

/-- Compare the frozen hit main term with its reduced Euler factor
times the cube integral. The error depends on the affine data only
through two reciprocal sums over the exceptional primes. -/
public theorem maynard_hit_other_exception_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K L : NNReal,
      ∀ (A B : ι → ℕ) (m : ι) (W : ℕ),
        (∀ i, (A i).Coprime (B i)) →
          ∀ (E : Finset ℕ),
            (∀ p,
                p.Prime →
                  p ∉ E →
                  2 * Fintype.card ι < p ∧
                    W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) →
              ∀ {S₀ T₀ : ℝ},
                (∑ p ∈ E, 1 / (p : ℝ)) ≤ S₀ →
                  (∑ p ∈ E, Real.log p / (p : ℝ)) ≤ T₀ →
                    ∀ {R : ℕ},
                      1 < R →
                        let k := Fintype.card ι
                        let d := Fintype.card { i // i ≠ m }
                        let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
                        let S := C * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) + S₀)
                        let T := (2 * k * C) * ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) + T₀)
                        let t := 1 / Real.log R
                        let J := maynardHitOtherEulerFactor A B W R m
                        |maynardHitFrozenMain A B W R m / (Real.log R) ^ d -
                              J * maynardHitOtherIntegral m| ≤
                          Real.exp S *
                            ((K : ℝ) * t * T * (1 + t) ^ k + ((1 + t) ^ k - 1 + (L : ℝ) * t)) := by
  obtain ⟨K, L, hKL⟩ := maynard_hit_other_integral_error (ι := ι)
  refine ⟨K, L, ?_⟩
  intro A B m W hAB E hE S₀ T₀ hS₀ hT₀ R hR k d C S T t J
  let P := (Finset.range (R + 1)).filter Nat.Prime
  let τ := { i // i ≠ m }
  let Bx := Fintype.piFinset (fun _ : τ ↦ Finset.Icc 1 R)
  let δ (p : ↥P) := C * (1 / (p.val : ℝ)) ^ (if p.val ∉ E then 2 else 1)
  let V := ∑ p, (2 * k * Real.log p.val) * δ p
  let M := (1 + t) ^ k
  have hd : d ≤ k := Fintype.card_le_of_injective (fun i : τ ↦ i.val) Subtype.val_injective
  have h₀ : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have ht : 0 ≤ t := one_div_nonneg.mpr h₀.le
  have hC : 0 ≤ C :=
    mul_nonneg (pow_nonneg (by norm_num only) _)
      (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
  have hV : 0 ≤ V :=
    Finset.sum_nonneg fun p _ ↦
      mul_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _))
        (mul_nonneg hC (pow_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) _))
  obtain ⟨hS, hT⟩ := euler_moment_sums_le (P := P) E k
  have hS' : Real.exp (∑ p, δ p) ≤ Real.exp S :=
    Real.exp_le_exp.mpr (hS.trans (mul_le_mul_of_nonneg_left (add_le_add_right hS₀ _) hC))
  have hT' : V ≤ T :=
    hT.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hT₀ _)
        (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hC))
  have hpow : (1 + t) ^ d ≤ M := pow_le_pow_right₀ (le_add_of_nonneg_right ht) hd
  have hBM : (∑ b ∈ Bx, (1 : ℝ) / ((∏ i, b i : ℕ) : ℝ)) / (Real.log R) ^ d ≤ M := by
    refine (div_le_div_of_nonneg_right (harmonic_tuple_box_le hR.le) (pow_nonneg h₀.le _)).trans ?_
    rw [← div_pow, add_div, div_self h₀.ne']
    exact (add_comm t 1) ▸ hpow
  obtain ⟨hJ, hmoment⟩ := maynard_hit_other_euler_bounds A B m W R hAB E hE
  have hraw := hKL A B m W hR hAB
  have hJ' : |J| ≤ Real.exp S := hJ.trans hS'
  have hB₀ : 0 ≤ (∑ b ∈ Bx, (1 : ℝ) / ((∏ i, b i : ℕ) : ℝ)) / (Real.log R) ^ d :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg _))
      (pow_nonneg h₀.le _)
  have hE₀ : 0 ≤ (1 + t) ^ d - 1 + (L : ℝ) * t :=
    add_nonneg (sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right ht)))
      (mul_nonneg L.coe_nonneg ht)
  have hmain :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left (hmoment.trans (mul_le_mul hS' hT' hV (Real.exp_pos _).le))
        (mul_nonneg K.coe_nonneg ht))
      hBM hB₀
      (mul_nonneg (mul_nonneg K.coe_nonneg ht) (mul_nonneg (Real.exp_pos _).le (hV.trans hT')))
  have hmesh :=
    mul_le_mul hJ' (add_le_add_left (sub_le_sub_right hpow 1) ((L : ℝ) * t)) hE₀ (Real.exp_pos _).le
  dsimp only at hraw
  have he : (K : ℝ) / Real.log R = (K : ℝ) * t := (mul_one_div _ _).symm
  rw [mul_div_assoc, he] at hraw
  refine (hraw.trans (add_le_add hmain hmesh)).trans_eq ?_
  dsimp only [M]
  ring

/-- Bound the reduced hit-integral error by Mertens' reciprocal
prime estimates and the logarithm of the exceptional product. The
constants are independent of the affine forms and cutoffs. -/
public theorem maynard_hit_other_mertens_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K L : NNReal,
      ∃ M : ℝ,
        0 ≤ M ∧
          ∀ᶠ H : ℕ in Filter.atTop,
            ∀ (A B : ι → ℕ) (m : ι) {W : ℕ},
              (∀ i, (A i).Coprime (B i)) →
                W ≠ 0 →
                  affineRootBadProduct Finset.univ A B ≠ 0 →
                    ∀ {R : ℕ},
                      1 < R →
                        let k := Fintype.card ι
                        let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
                        let Q := W * affineRootBadProduct Finset.univ A B
                        let d := Fintype.card { i // i ≠ m }
                        let u := Real.log (Real.log H) + M
                        let S :=
                          C * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) + (u + (Real.log Q / H) / Real.log H))
                        let T :=
                          (2 * k * C) *
                            ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) +
                              (Real.log H * u + Real.log Q / H))
                        let t := 1 / Real.log R
                        let J := maynardHitOtherEulerFactor A B W R m
                        |maynardHitFrozenMain A B W R m / (Real.log R) ^ d -
                              J * maynardHitOtherIntegral m| ≤
                          Real.exp S *
                            ((K : ℝ) * t * T * (1 + t) ^ k +
                              (((1 + t) ^ k - 1) + (L : ℝ) * t)) := by
  obtain ⟨K, L, h⟩ := maynard_hit_other_exception_error (ι := ι)
  obtain ⟨M, hM, hp⟩ := prime_recip_prefix_eventually_le
  refine ⟨K, L, M, hM, ?_⟩
  filter_upwards [hp, Filter.eventually_gt_atTop (1 : ℕ),
    Filter.eventually_ge_atTop (2 * Fintype.card ι)] with H hp hH hk
  intro A B m W hAB hW hA R hR
  obtain ⟨hgood, hS, hT⟩ := maynard_exceptional_prime_bounds A B hW hA hH hk
  have hw := prime_recip_log_prefix_le hp
  exact h A B m W hAB _ hgood (hS.trans (add_le_add_left hp _)) (hT.trans (add_le_add_left hw _)) hR

/-- The local factors of the common hit Euler product lie in the
unit interval. -/
private theorem hit_factor_mem_Icc (P₀ P : Finset ℕ) (A : ℕ) (hp : ∀ p ∈ P₀, p.Prime) :
    maynardHitEulerFactor P₀ P A ∈ Set.Icc 0 1 := by
  have h (p : ℕ) (h : p ∈ P₀) :
    (if p ∈ P ∧ ¬p ∣ A then 1 else 1 - 1 / (p : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    split
    · exact ⟨zero_le_one, le_rfl⟩
    · exact
        ⟨sub_nonneg.mpr
            ((div_le_iff₀ (Nat.cast_pos.mpr (hp p h).pos)).mpr
              (by
                rw [one_mul]; exact Nat.one_le_cast.mpr (hp p h).one_lt.le)),
          sub_le_self _ (one_div_nonneg.mpr (Nat.cast_nonneg _))⟩
  exact
    ⟨Finset.prod_nonneg (fun p hp ↦ (h p hp).1),
      Finset.prod_le_one₀ (fun p hp ↦ (h p hp).1) (fun p hp ↦ (h p hp).2)⟩

/-- The integral approximation of the prime-hit main term, normalized
by its natural sieve-logarithm power, has the diagonal Euler factor
times one common hit factor. The additional error terms come from
rounding the hit integral and replacing the retained pair kernel. -/
public theorem maynard_hit_integral_exception_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C₁ C₂ : ℝ,
      0 ≤ C₁ ∧
        0 ≤ C₂ ∧
          ∃ K L : NNReal,
            ∀ (A B : ι → ℕ) (m : ι) (W : ℕ),
              (∀ i, (A i).Coprime (B i)) →
                ∀ (E : Finset ℕ),
                  (∀ p,
                      p.Prime →
                        p ∉ E →
                        2 * Fintype.card ι < p ∧
                          W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) →
                    ∀ {S₀ T₀ : ℝ},
                      (∑ p ∈ E, 1 / (p : ℝ)) ≤ S₀ →
                        (∑ p ∈ E, Real.log p / (p : ℝ)) ≤ T₀ →
                          ∀ {R : ℕ},
                            1 < R →
                              let k := Fintype.card ι
                              let d := k - 1
                              let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
                              let S := C * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) + S₀)
                              let T := (2 * k * C) * ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) + T₀)
                              let t := 1 / Real.log R
                              let P := (Finset.range (R + 1)).filter Nat.Prime
                              let J :=
                                ∏ p ∈ P,
                                  (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ k
                              let H := maynardHitEulerFactor P (maynardHitPrimeSupport k W R) (A m)
                              |maynardHitIntegralMain A B W R m / (Real.log R) ^ (d + 2) -
                                    H * J * maynardHitOtherIntegral m| ≤
                                Real.exp S *
                                    ((K : ℝ) * t * T * (1 + t) ^ k +
                                      ((1 + t) ^ k - 1 + (L : ℝ) * t)) +
                                  (C₁ * (2 * t + t ^ 2) + C₂ * t) * (1 + t) ^ d := by
  obtain ⟨C₁, hC₁, h₁⟩ := maynard_hit_integral_unit_error (ι := ι)
  obtain ⟨C₂, hC₂, h₂⟩ := maynard_hit_unit_frozen_error (ι := ι)
  obtain ⟨K, L, h₃⟩ := maynard_hit_other_exception_error (ι := ι)
  refine ⟨C₁, C₂, hC₁, hC₂, K, L, ?_⟩
  intro A B m W hAB E hE S₀ T₀ hS hT R hR k d C S T t P J H
  let l := Real.log (R : ℝ)
  let G := maynardHitIntegralMain A B W R m
  let U := maynardHitUnitMain A B W R m
  let F := maynardHitFrozenMain A B W R m
  let O := maynardHitOtherEulerFactor A B W R m
  let I := maynardHitOtherIntegral m
  let M := (1 + t) ^ d
  have hl : 0 < l := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have ht : 0 ≤ t := one_div_nonneg.mpr hl.le
  have hH :=
    hit_factor_mem_Icc P (maynardHitPrimeSupport k W R) (A m)
      (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  have hH₂ : H ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hH.1 hH.2 2
  have hdim : Fintype.card { i // i ≠ m } = d :=
    (Fintype.card_subtype_compl (· = m)).trans (congrArg (k - ·) (Fintype.card_subtype_eq m))
  have hratio : (1 + l) ^ d / l ^ d = M := by rw [← div_pow, add_div, div_self hl.ne', add_comm]
  have hU : |G / l ^ (d + 2) - H ^ 2 * (U / l ^ d)| ≤ C₁ * (2 * t + t ^ 2) * M := by
    have ha : |G - (H * l) ^ 2 * U| ≤ H ^ 2 * ((2 * l + 1) * (C₁ * (1 + l) ^ d)) :=
      h₁ A B m W R hAB hR
    have hq := div_le_div_of_nonneg_right ha (pow_nonneg hl.le (d + 2))
    have hk : (H * l) ^ 2 * U / l ^ (d + 2) = H ^ 2 * (U / l ^ d) := by
      rw [pow_add, mul_pow]
      apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ hl.ne') (pow_ne_zero _ hl.ne'))).2
      calc
        _ = H ^ 2 * ((U / l ^ d) * l ^ d) * l ^ 2 := by
          rw [div_mul_cancel₀ _ (pow_ne_zero _ hl.ne')]
          ring
        _ = _ := by ring
    rw [← hk, ← sub_div, abs_div, abs_of_pos (pow_pos hl _)]
    refine hq.trans ?_
    calc
      _ = H ^ 2 * (C₁ * (2 * t + t ^ 2) * M) := by
        rw [← hratio, pow_add]
        have ht₂ : (2 * l + 1) / l ^ 2 = 2 * t + t ^ 2 := by
          rw [add_div, show t = 1 / l from rfl, one_div_pow, mul_one_div]
          rw [pow_two, div_mul_eq_div_div, mul_div_cancel_right₀ _ hl.ne']
        rw [← ht₂, div_eq_mul_inv, mul_inv_rev]
        simp only [div_eq_mul_inv]
        ring
      _ ≤ _ :=
        mul_le_of_le_one_left
          (mul_nonneg (mul_nonneg hC₁ (add_nonneg (mul_nonneg zero_le_two ht) (sq_nonneg _)))
            (pow_nonneg (add_nonneg zero_le_one ht) _))
          hH₂
  have hF : |H ^ 2 * (U / l ^ d) - H ^ 2 * (F / l ^ d)| ≤ C₂ * t * M := by
    have ha : |U - F| ≤ C₂ / l * (1 + l) ^ d := h₂ A B m W R hAB hR
    rw [← mul_sub, ← sub_div, abs_mul, abs_of_nonneg (sq_nonneg H), abs_div,
      abs_of_pos (pow_pos hl _)]
    refine
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha (pow_nonneg hl.le _))
            (sq_nonneg H)).trans
        ?_
    rw [mul_div_assoc, hratio, div_eq_mul_one_div]
    exact
      mul_le_of_le_one_left
        (mul_nonneg (mul_nonneg hC₂ ht) (pow_nonneg (add_nonneg zero_le_one ht) _)) hH₂
  have hp := h₃ A B m W hAB E hE hS hT hR
  dsimp only at hp
  rw [hdim] at hp
  have hHO : H * O = J := maynard_hit_other_euler_mul A B W R m hAB
  have hprod : H ^ 2 * (O * I) = H * J * I := by
    rw [← hHO]; ring
  have hlast :=
    (mul_le_mul_of_nonneg_left hp (sq_nonneg H)).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans hp) hH₂)
  rw [← abs_of_nonneg (sq_nonneg H), ← abs_mul, mul_sub, hprod] at hlast
  exact
    ((abs_sub_le _ (H ^ 2 * (U / l ^ d)) _).trans
          (add_le_add hU
            ((abs_sub_le _ (H ^ 2 * (F / l ^ d)) _).trans (add_le_add hF hlast)))).trans_eq
      (by
        dsimp only [M]; ring)

/-- The common hit factor can decrease only at exceptional primes.
It is bounded below by their reciprocal cost. -/
public theorem maynard_hit_factor_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (m : ι) (W R : ℕ) (E : Finset ℕ)
    (hE :
      ∀ p,
        p.Prime →
          p ∉ E → 2 * Fintype.card ι < p ∧ W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B)
    {s : ℝ} (hs : (∑ p ∈ E, 1 / (p : ℝ)) ≤ s) :
    let P := (Finset.range (R + 1)).filter Nat.Prime
    Real.exp (-(2 * s)) ≤
      maynardHitEulerFactor P (maynardHitPrimeSupport (Fintype.card ι) W R) (A m) := by
  intro P
  let Q := maynardHitPrimeSupport (Fintype.card ι) W R
  let w (p : ℕ) : ℝ := if p ∈ E then 1 / (p : ℝ) else 0
  have hw : (∑ p ∈ P, w p) ≤ s := by
    dsimp only [w]
    rw [← Finset.sum_filter]
    exact
      (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
            (fun p _ _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg p))).trans
        hs
  calc
    _ ≤ Real.exp (-(2 * ∑ p ∈ P, w p)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hw zero_le_two))
    _ = ∏ p ∈ P, Real.exp (-(2 * w p)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun p _ ↦ (Real.exp_pos _).le) fun p hp ↦ ?_
      have hp' := (Finset.mem_filter.mp hp).2
      by_cases he : p ∈ E
      · change Real.exp (-(2 * w p)) ≤ if p ∈ Q ∧ ¬p ∣ A m then 1 else 1 - 1 / (p : ℝ)
        dsimp only [w]
        rw [ite_eq_left he]
        split
        · exact
            Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg zero_le_two (one_div_nonneg.mpr (Nat.cast_nonneg p))))
        · simpa only [Nat.cast_one, mul_one, pow_one] using prime_harmonic_pow_lower hp' 1
      · obtain ⟨hsize, hW, hb⟩ := hE p hp' he
        have hQ : p ∈ Q := Finset.mem_filter.mpr ⟨hp, hW, hsize⟩
        have hn : ¬p ∣ A m := fun hm ↦
          hb ((hm.trans (Finset.dvd_prod_of_mem A (Finset.mem_univ m))).trans (dvd_mul_right _ _))
        change Real.exp (-(2 * w p)) ≤ if p ∈ Q ∧ ¬p ∣ A m then 1 else 1 - 1 / (p : ℝ)
        dsimp only [w]
        rw [ite_eq_right he, mul_zero, neg_zero, Real.exp_zero, ite_eq_left ⟨hQ, hn⟩]

/-- If the initial modulus contains all excluded small primes and
the slope and modulus fit under the cutoff, the common prime-hit
factor is the Euler product for the totient of their product. -/
public theorem maynard_hit_factor_totient {a W Z k : ℕ} (ha : 0 < a) (hW : 0 < W) (haZ : a ≤ Z)
    (hWZ : W ≤ Z) (hsmall : ∀ p, p.Prime → p ≤ 2 * k → p ∣ W) :
    let P := (Finset.range (Z + 1)).filter Nat.Prime
    maynardHitEulerFactor P (maynardHitPrimeSupport k W Z) a =
      ((a * W).totient : ℝ) / (a * W : ℕ) := by
  intro P
  have hAW : a * W ≠ 0 := (Nat.mul_pos ha hW).ne'
  have hf (p : ℕ) (hp : p ∈ P) : (p ∈ maynardHitPrimeSupport k W Z ∧ ¬p ∣ a) ↔ ¬p ∣ a * W := by
    have hprime := (Finset.mem_filter.mp hp).2
    constructor
    · rintro ⟨hp', hpa⟩ h
      exact
        ((hprime.dvd_mul.mp h).resolve_left hpa) |>
          (hprime.coprime_iff_not_dvd.mp (Finset.mem_filter.mp hp').2.1.symm)
    · intro h
      have hpa : ¬p ∣ a := fun hpa ↦ h (dvd_mul_of_dvd_left hpa W)
      have hpW : ¬p ∣ W := fun hpW ↦ h (dvd_mul_of_dvd_right hpW a)
      exact
        ⟨Finset.mem_filter.mpr
            ⟨hp, (hprime.coprime_iff_not_dvd.mpr hpW).symm,
              lt_of_not_ge fun hle ↦ hpW (hsmall p hprime hle)⟩,
          hpa⟩
  have hset : (P.filter fun p ↦ p ∣ a * W) = (a * W).primeFactors := by
    ext p
    refine
      ⟨fun h ↦
        Nat.mem_primeFactors.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2, (Finset.mem_filter.mp h).2, hAW⟩,
        ?_⟩
    intro h
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
    have hpZ :=
      (hp.dvd_mul.mp hd).elim (fun h ↦ (Nat.le_of_dvd ha h).trans haZ)
        (fun h ↦ (Nat.le_of_dvd hW h).trans hWZ)
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpZ), hp⟩, hd⟩
  have he := congrArg (fun x : ℚ ↦ (x : ℝ)) (Nat.totient_eq_mul_prod_factors (a * W))
  simp only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
    Rat.cast_natCast] at he
  unfold maynardHitEulerFactor
  calc
    _ = ∏ p ∈ P, if p ∣ a * W then (1 - 1 / (p : ℝ)) else 1 := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      by_cases h : p ∣ a * W
      · rw [ite_eq_right ((hf p hp).not.mpr (not_not.mpr h)), ite_eq_left h]
      · rw [ite_eq_left ((hf p hp).mpr h), ite_eq_right h]
    _ = _ := by
      rw [← Finset.prod_filter, hset, he, mul_comm ((a * W : ℕ) : ℝ),
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hAW)]
      simp only [one_div]

/-- After this cancellation the prime-count prefactor is the
slope-normalized count divided by the initial modulus. -/
public theorem maynard_hit_prefactor_eq {a W Z k : ℕ} (ha : 0 < a) (hW : 0 < W) (haZ : a ≤ Z)
    (hWZ : W ≤ Z) (hsmall : ∀ p, p.Prime → p ≤ 2 * k → p ∣ W) (n : ℝ) :
    let P := (Finset.range (Z + 1)).filter Nat.Prime
    ((a.totient : ℝ) / ((a * W).totient : ℝ) * n) *
        maynardHitEulerFactor P (maynardHitPrimeSupport k W Z) a =
      (((a.totient : ℝ) / a) * n) / W := by
  intro P
  rw [maynard_hit_factor_totient ha hW haZ hWZ hsmall, mul_comm (_ / _ * n), ← mul_assoc,
    div_mul_div_comm, mul_comm (((a * W).totient : ℝ))]
  have hφ : ((a * W).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.mul_pos ha hW)).ne'
  rw [mul_div_mul_right _ _ hφ, Nat.cast_mul, div_mul_eq_div_div]
  rw [div_eq_mul_inv _ (W : ℝ), div_eq_mul_inv (_ * n) (W : ℝ)]
  ring

/-- Both Euler factors in the prime-hit main term are positive.
The reciprocal sum of the exceptional primes controls their product. -/
public theorem maynard_hit_product_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (m : ι) (W R : ℕ) (hAB : ∀ i, (A i).Coprime (B i)) (E : Finset ℕ)
    (hE :
      ∀ p,
        p.Prime →
          p ∉ E → 2 * Fintype.card ι < p ∧ W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B)
    {s : ℝ} (hs : (∑ p ∈ E, 1 / (p : ℝ)) ≤ s) :
    let k := Fintype.card ι
    let P := (Finset.range (R + 1)).filter Nat.Prime
    let H := maynardHitEulerFactor P (maynardHitPrimeSupport k W R) (A m)
    let J := ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ k
    Real.exp (-(2 * (k + 1 : ℕ) * s)) ≤ H * J := by
  intro k P H J
  have hh : Real.exp (-(2 * s)) ≤ H := maynard_hit_factor_lower A B m W R E hE hs
  have hj : Real.exp (-(2 * (k : ℝ) * s)) ≤ J :=
    maynard_euler_product_lower A B W hAB P E (fun _ hp ↦ (Finset.mem_filter.mp hp).2) hE hs
  have h := mul_le_mul hh hj (Real.exp_pos _).le ((Real.exp_pos _).le.trans hh)
  rw [← Real.exp_add] at h
  rw [show -(2 * s) + -(2 * (k : ℝ) * s) = -(2 * (k + 1 : ℕ) * s)
      by
      simp only [Nat.cast_add, Nat.cast_one]
      ring] at h
  exact h

/-- Bound rounding and row replacement errors by a single term
linear in the inverse sieve logarithm. -/
private theorem hit_extra_error_le (k : ℕ) {C₁ C₂ t : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (ht₀ : 0 ≤ t)
    (ht : t ≤ 1) :
    (C₁ * (2 * t + t ^ 2) + C₂ * t) * (1 + t) ^ (k - 1) ≤ ((3 * C₁ + C₂) * 2 ^ k) * t := by
  have hpow : (1 + t) ^ (k - 1) ≤ (2 : ℝ) ^ k :=
    (pow_le_pow_left₀ (add_nonneg zero_le_one ht₀) (by linarith only [ht]) _).trans
      (pow_le_pow_right₀ (by norm_num only) (Nat.sub_le _ _))
  have hsq : t ^ 2 ≤ t := by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left ht ht₀
  have hc : 0 ≤ C₁ * (2 * t + t ^ 2) + C₂ * t :=
    add_nonneg (mul_nonneg hC₁ (add_nonneg (mul_nonneg zero_le_two ht₀) (sq_nonneg _)))
      (mul_nonneg hC₂ ht₀)
  have hb : C₁ * (2 * t + t ^ 2) + C₂ * t ≤ C₁ * (2 * t + t) + C₂ * t :=
    add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right hsq _) hC₁) _
  calc
    _ ≤ (C₁ * (2 * t + t) + C₂ * t) * 2 ^ k :=
      mul_le_mul hb hpow (pow_nonneg (add_nonneg zero_le_one ht₀) _) (hc.trans hb)
    _ = _ := by ring

/-- The normalized prime-hit integral converges uniformly to its cube
integral after division by the two Euler factors. The affine forms and
initial modulus may vary subject to a logarithmic size bound. -/
public theorem maynard_hit_integral_tendsto_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (A B : ι → ℕ) (m : ι) {W : ℕ},
        (∀ i, (A i).Coprime (B i)) →
          W ≠ 0 →
            affineRootBadProduct Finset.univ A B ≠ 0 →
              Real.log (W * affineRootBadProduct Finset.univ A B : ℕ) ≤ a * Real.log (N + 1 : ℕ) →
                let R := N + 1
                let P := (Finset.range (R + 1)).filter Nat.Prime
                let k := Fintype.card ι
                let J := ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ k
                let H := maynardHitEulerFactor P (maynardHitPrimeSupport k W R) (A m)
                |maynardHitIntegralMain A B W R m / (Real.log R) ^ (k - 1 + 2) / (H * J) -
                      maynardHitOtherIntegral m| ≤
                  ε := by
  obtain ⟨C₁, C₂, hC₁, hC₂, K, L, hKL⟩ := maynard_hit_integral_exception_error (ι := ι)
  let k := Fintype.card ι
  let L' := (L : ℝ) + (3 * C₁ + C₂) * 2 ^ k
  have hL' : 0 ≤ L' :=
    add_nonneg L.coe_nonneg
      (mul_nonneg (add_nonneg (mul_nonneg (by norm_num only) hC₁) hC₂) (pow_nonneg zero_le_two _))
  filter_upwards [maynard_euler_budget_small (ι := ι) (k + 1) ha hε K.coe_nonneg hL'] with N hN
  intro A B m W hAB hW hA hQ R P k' J H
  obtain ⟨E, S₀, T₀, hE, hS, hT, hbudget⟩ := hN.2.2 A B hW hA hQ
  have hR : 1 < R := Nat.succ_lt_succ hN.1
  let d := k - 1
  let t := 1 / Real.log (R : ℝ)
  let C : ℝ := 3 ^ k * (1 + 2 * (k : ℝ))
  let S := C * ((∑' p : ℕ, 1 / (p : ℝ) ^ 2) + S₀)
  let T := (2 * k * C) * ((∑' p : ℕ, Real.log p / (p : ℝ) ^ 2) + T₀)
  let X := maynardHitIntegralMain A B W R m / (Real.log R) ^ (d + 2)
  let I := maynardHitOtherIntegral m
  let Y := (K : ℝ) * t * T * (1 + t) ^ k + ((1 + t) ^ k - 1 + L' * t)
  have hS₀ : 0 ≤ S₀ := (Finset.sum_nonneg fun p _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg p)).trans hS
  have hS' : 0 ≤ S :=
    mul_nonneg
      (mul_nonneg (pow_nonneg (by norm_num only) _)
        (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _))))
      (add_nonneg (tsum_nonneg fun _ ↦ one_div_nonneg.mpr (sq_nonneg _)) hS₀)
  have ht₀ : 0 ≤ t := one_div_nonneg.mpr (Real.log_natCast_nonneg _)
  have ht : t ≤ 1 := div_le_one_of_le₀ hN.2.1 (Real.log_natCast_nonneg _)
  have he :=
    (hit_extra_error_le k hC₁ hC₂ ht₀ ht).trans
      (le_mul_of_one_le_left
        (mul_nonneg
          (mul_nonneg (add_nonneg (mul_nonneg (by norm_num only) hC₁) hC₂)
            (pow_nonneg zero_le_two _))
          ht₀)
        (Real.one_le_exp_iff.mpr hS'))
  have hx : |X - H * J * I| ≤ Real.exp S * Y := by
    have herr := hKL A B m W hAB E hE hS hT hR
    have hh :=
      add_le_add_right he
        (Real.exp S * ((K : ℝ) * t * T * (1 + t) ^ k + ((1 + t) ^ k - 1 + (L : ℝ) * t)))
    refine (herr.trans hh).trans_eq ?_
    dsimp only [Y, L']
    ring
  have hlo : Real.exp (-(2 * (k + 1 : ℕ) * S₀)) ≤ H * J :=
    maynard_hit_product_lower A B m W R hAB E hE hS
  have hp : 0 < H * J := (Real.exp_pos _).trans_le hlo
  have hi : (H * J)⁻¹ ≤ Real.exp (2 * (k + 1 : ℕ) * S₀) := by
    have h := (inv_le_inv₀ hp (Real.exp_pos _)).mpr hlo
    rwa [← Real.exp_neg, neg_neg] at h
  have heq : |X / (H * J) - I| = |X - H * J * I| * (H * J)⁻¹ := by
    have hd : (H * J * I) / (H * J) = I := by
      rw [mul_comm (H * J) I, mul_div_cancel_right₀ _ hp.ne']
    calc
      _ = |X / (H * J) - (H * J * I) / (H * J)| := by rw [hd]
      _ = _ := by rw [← sub_div, div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le)]
  change |X / (H * J) - I| ≤ ε
  rw [heq]
  refine (mul_le_mul hx hi (inv_nonneg.mpr hp.le) ((abs_nonneg _).trans hx)).trans ?_
  rw [mul_right_comm, ← Real.exp_add]
  exact hbudget

/-- The prime-count main term with the concrete Maynard coefficients
is uniformly approximated by the slice integral times the totient,
prime-count, logarithmic and Euler factors. The bound also applies
when the prime-count prefactor vanishes. -/
public theorem maynard_hit_prime_main_eventually {ι : Type*} [Fintype ι] [DecidableEq ι] {a ε : ℝ}
    (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (A B : ι → ℕ) (W v : ℕ) (m : ι) (T : Finset ℕ),
        (∀ i, (A i).Coprime (B i)) →
          (A m * v + B m).Coprime W →
            W ≠ 0 →
              affineRootBadProduct Finset.univ A B ≠ 0 →
                Real.log (W * affineRootBadProduct Finset.univ A B : ℕ) ≤ a * Real.log (n + 1 : ℕ) →
                  let R := n + 1
                  let k := Fintype.card ι
                  let P := (Finset.range (R + 1)).filter Nat.Prime
                  let J := ∏ p ∈ P, (1 + ∑ i, maynardEulerAlpha A B W p i) * (1 - 1 / (p : ℝ)) ^ k
                  let H := maynardHitEulerFactor P (maynardHitPrimeSupport k W R) (A m)
                  let N := ((A m).totient : ℝ) / (((A m) * W).totient : ℝ) * T.card
                  let S := N * (Real.log R ^ (k + 1) * (H * J))
                  |maynardHitPrimeMain A B W v R m T - S * maynardHitOtherIntegral m| ≤ ε * S := by
  obtain ⟨q, hq, hrate⟩ := maynard_hit_integral_rate (ι := ι) ha
  obtain ⟨M, hM, hprefix⟩ := prime_recip_prefix_eventually_le
  let k := Fintype.card ι
  let j := 2 * (k + 1)
  let l (n : ℕ) := Real.log (n + 1 : ℕ)
  let D (n : ℕ) := ⌈l n⌉₊
  let r (n : ℕ) := Real.log (D n : ℝ)
  let C := q * Real.exp ((j : ℝ) * (M + a))
  have hC : 0 ≤ C := mul_nonneg hq (Real.exp_nonneg _)
  have hstep := Filter.tendsto_add_atTop_nat 1
  have hl : Filter.Tendsto l Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hstep)
  have hD : Filter.Tendsto D Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun i ↦
      (hl.eventually_ge_atTop (i : ℝ)).mono fun n hn ↦ Nat.cast_le.mp (hn.trans (Nat.le_ceil (l n)))
  have hr : Filter.Tendsto r Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hD)
  have hlim : Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ (6 + j) / x) Filter.atTop (nhds 0) := by
    have h :=
      (isLittleO_log_rpow_rpow_atTop ((6 + j : ℕ) : ℝ)
          (show (0 : ℝ) < 1 from zero_lt_one)).tendsto_div_nhds_zero
    simpa only [Real.rpow_one, Real.rpow_natCast] using h
  have hlim' := (hlim.const_mul (2 * C)).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hD)
  have hε' : 2 * C * 0 < ε / 2 := by
    rw [mul_zero]; exact half_pos hε
  have hb := hlim'.eventually (eventually_lt_nhds hε')
  have hInt := maynard_hit_integral_tendsto_uniform (ι := ι) ha (half_pos hε)
  filter_upwards [hstep.eventually hrate, hInt, hD.eventually hprefix, hl.eventually_ge_atTop 1,
    hD.eventually_gt_atTop 1, hD.eventually_ge_atTop (2 * k), hr.eventually_ge_atTop 1, hb] with n
    hrate hInt hpre hl₁ hD₁ hDk hr₁ hb
  intro A B W v m T hAB hv hW hbad hlog R k' P J H N S
  let Q := W * affineRootBadProduct Finset.univ A B
  let E := ((Finset.range (2 * k + 1)).filter Nat.Prime) ∪ Q.primeFactors
  let s₀ := Real.log (r n) + M + a
  let G := H * J
  let U := Real.log R ^ (k + 1)
  let F := maynardHitIntegralMain A B W R m
  let I := maynardHitOtherIntegral m
  let X := maynardHitPrimeMain A B W v R m T
  have hl₀ : 0 < l n := zero_lt_one.trans_le hl₁
  have hD₀ : 0 < (D n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hD₁)
  have hr₀ : 0 < r n := zero_lt_one.trans_le hr₁
  have hD₂ : (D n : ℝ) ≤ 2 * l n := by
    have h := Nat.ceil_lt_add_one hl₀.le
    linarith only [h, hl₁]
  have hqD : Real.log Q / (D n : ℝ) ≤ a :=
    (div_le_iff₀ hD₀).mpr (hlog.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil (l n)) ha))
  have hqr : (Real.log Q / (D n : ℝ)) / r n ≤ a :=
    (div_le_iff₀ hr₀).mpr
      (hqD.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr₁ ha))
  obtain ⟨hE, hs, _⟩ := maynard_exceptional_prime_bounds A B hW hbad hD₁ hDk
  have hs₀ : (∑ p ∈ E, 1 / (p : ℝ)) ≤ s₀ := hs.trans (add_le_add hpre hqr)
  have hG : Real.exp (-((j : ℝ) * s₀)) ≤ G := by
    simpa only [j, Nat.cast_mul, Nat.cast_ofNat] using
      maynard_hit_product_lower A B m W R hAB E hE hs₀
  have hG₀ := (Real.exp_pos _).trans_le hG
  have hinv : G⁻¹ ≤ Real.exp ((j : ℝ) * s₀) := by
    have h := (inv_le_inv₀ hG₀ (Real.exp_pos _)).mpr hG
    rwa [← Real.exp_neg, neg_neg] at h
  have ht : 1 / l n ≤ 2 / (D n : ℝ) :=
    (div_le_div_iff₀ hl₀ hD₀).mpr (by simpa only [one_mul] using hD₂)
  have he : Real.exp ((j : ℝ) * s₀) = Real.exp ((j : ℝ) * (M + a)) * (r n) ^ j := by
    have h : (j : ℝ) * s₀ = (j : ℝ) * (M + a) + Real.log (r n) * (j : ℝ) := by
      dsimp only [s₀]
      ring
    rw [h, Real.exp_add, ← Real.rpow_def_of_pos hr₀, Real.rpow_natCast]
  have hsml : (q * (r n) ^ 6 / l n) * G⁻¹ ≤ ε / 2 := by
    calc
      _ ≤ (q * (r n) ^ 6 / l n) * Real.exp ((j : ℝ) * s₀) :=
        mul_le_mul_of_nonneg_left hinv (div_nonneg (mul_nonneg hq (pow_nonneg hr₀.le _)) hl₀.le)
      _ = (C * (r n) ^ (6 + j)) * (1 / l n) := by
        rw [he, pow_add]; dsimp only [C]; ring
      _ ≤ (C * (r n) ^ (6 + j)) * (2 / (D n : ℝ)) :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg hC (pow_nonneg hr₀.le _))
      _ = 2 * C * ((r n) ^ (6 + j) / (D n : ℝ)) := by ring
      _ ≤ _ := hb.le
  have hloss : q * (r n) ^ 6 / l n ≤ (ε / 2) * G := (div_le_iff₀ hG₀).mp (by rwa [div_eq_mul_inv])
  have hU : 0 < U := pow_pos hl₀ _
  have hN : 0 ≤ N :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hraw := hrate A B W v m T hAB hv hW hbad hlog
  have h₁ : |X - N * F| ≤ (ε / 2) * S := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hloss hU.le) hN
    refine (hraw.trans h).trans_eq ?_
    dsimp only [S]
    ring
  have hk : k - 1 + 2 = k + 1 := by
    have hk₁ : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨m⟩
    rw [show (2 : ℕ) = 1 + 1 by rfl, ← Nat.add_assoc, Nat.sub_add_cancel hk₁]
  have hi := hInt A B m hAB hW hbad hlog
  dsimp only at hi
  change |F / Real.log R ^ (k - 1 + 2) / G - I| ≤ ε / 2 at hi
  rw [hk, div_div] at hi
  have hUG : 0 < U * G := mul_pos hU hG₀
  have heq : F / (U * G) - I = (F - U * G * I) / (U * G) := by
    rw [sub_div, mul_comm (U * G) I, mul_div_cancel_right₀ _ hUG.ne']
  change |F / (U * G) - I| ≤ ε / 2 at hi
  rw [heq, abs_div, abs_of_pos hUG] at hi
  have h₂ : |N * F - S * I| ≤ (ε / 2) * S := by
    have hscale : N * (F - U * G * I) = N * F - S * I := by
      dsimp only [S]; ring
    rw [← hscale, abs_mul, abs_of_nonneg hN]
    refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ hUG).mp hi) hN).trans_eq ?_
    dsimp only [S]
    ring
  exact (((abs_sub_le X (N * F) (S * I)).trans (add_le_add h₁ h₂))).trans_eq (by ring)

end PseudoPrime.AnalyticNumberTheory.AGP
