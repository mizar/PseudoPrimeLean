/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveHitAggregate
import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveDiagonal
import PseudoPrime.NumberTheory.PrimeProducts

/-! # Harmonic expansion of the Maynard prime-hit profile -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Read the squarefree weight on the one-coordinate Euler box. The
local exponent can be zero or one, and a doubled prime kills the weight. -/
private theorem scalar_euler_weight (a : ℝ) (e : ℕ) :
    squarefreeEulerWeight (fun _ : Unit ↦ a) (fun _ ↦ e) =
      (if e = 0 then 1 else 0) + a * (if e = 1 then 1 else 0) := by
  simp only [squarefreeEulerWeight, Fintype.prod_unique, Fintype.sum_unique, ite_true]

/-- Zero weights exclude primes outside the allowed set, and the
one-coordinate squarefree weight excludes all nonsquarefree integers.
The remaining Euler factors are the product over the actual prime set. -/
private theorem scalar_euler_support {P Q : Finset ℕ} {n : ℕ} (hn : 0 < n) (hP : n.primeFactors ⊆ P)
    (a : ℕ → ℝ) :
    (∏ p ∈ P,
        squarefreeEulerWeight (fun _ : Unit ↦ if p ∈ Q then a p else 0)
          (fun _ ↦ n.factorization p)) =
      if Squarefree n ∧ n.primeFactors ⊆ Q then ∏ p ∈ n.primeFactors, a p else 0 := by
  let α (p : ℕ) := if p ∈ Q then a p else 0
  let f (p : ℕ) := squarefreeEulerWeight (fun _ : Unit ↦ α p) (fun _ ↦ n.factorization p)
  have hb (p : ℕ) (hp : p ∉ n.primeFactors) : f p = 1 := by
    have h := Finsupp.notMem_support_iff.mp (show p ∉ n.factorization.support from hp)
    simp only [f, scalar_euler_weight, h, ite_true, zero_ne_one, ite_false, mul_zero, add_zero]
  have hg (hs : Squarefree n) (p : ℕ) (hp : p ∈ n.primeFactors) : f p = α p := by
    obtain ⟨hp₁, hp₂, _⟩ := Nat.mem_primeFactors.mp hp
    dsimp only [f]
    rw [scalar_euler_weight, Nat.factorization_eq_one_of_squarefree hs hp₁ hp₂]
    simp only [one_ne_zero, ite_false, ite_true, mul_one, zero_add]
  change (∏ p ∈ P, f p) = _
  rw [← Finset.prod_subset hP (fun p _ hp ↦ hb p hp)]
  by_cases hs : Squarefree n
  · by_cases hQ : n.primeFactors ⊆ Q
    · rw [ite_eq_left ⟨hs, hQ⟩]
      exact Finset.prod_congr rfl fun p hp ↦ (hg hs p hp).trans (ite_eq_left (hQ hp))
    · rw [ite_eq_right (fun h ↦ hQ h.2)]
      obtain ⟨p, hp, hq⟩ := Finset.not_subset.mp hQ
      exact Finset.prod_eq_zero hp ((hg hs p hp).trans (ite_eq_right hq))
  · rw [ite_eq_right (fun h ↦ hs h.1)]
    obtain ⟨p, hp⟩ := not_forall.mp fun h ↦ hs (Nat.squarefree_of_factorization_le_one hn.ne' h)
    have hzero : n.factorization p ≠ 0 := fun h ↦ hp (h ▸ Nat.zero_le 1)
    have hone : n.factorization p ≠ 1 := fun h ↦ hp (h ▸ le_rfl)
    exact
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hzero)
        (by
          simp only [f, scalar_euler_weight, ite_eq_right hzero, ite_eq_right hone, mul_zero,
            add_zero])

/-- Reindex the weighted sum over prime subsets by their positive
squarefree products. The Euler weight vanishes on nonsquarefree products
and on products containing an excluded prime. -/
private theorem scalar_prime_subset_sum {P Q : Finset ℕ} (hQ : Q ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    {R : ℕ} (hcover : ∀ p, p.Prime → p ≤ R → p ∈ P) (a : ℕ → ℝ) (f : ℕ → ℝ) :
    let Bx := Fintype.piFinset (fun _ : Unit ↦ Finset.Icc 1 R)
    (∑ S ∈ Q.powerset with (∏ p ∈ S, p) ≤ R, f (∏ p ∈ S, p) * ∏ p ∈ S, a p) =
      ∑ r ∈ Bx with (∏ i, r i) ≤ R,
        f (r ()) *
          ∏ p ∈ P,
            squarefreeEulerWeight (fun _ : Unit ↦ if p ∈ Q then a p else 0)
              (fun i ↦ (r i).factorization p) := by
  intro Bx
  classical
  let T := Bx.filter fun r ↦ (∏ i, r i) ≤ R
  let U := T.filter fun r ↦ Squarefree (r ()) ∧ (r ()).primeFactors ⊆ Q
  have hpoint (r : Unit → ℕ) (hr : r ∈ T) :
    f (r ()) *
        (∏ p ∈ P,
          squarefreeEulerWeight (fun _ : Unit ↦ if p ∈ Q then a p else 0)
            (fun i ↦ (r i).factorization p)) =
      if Squarefree (r ()) ∧ (r ()).primeFactors ⊆ Q then f (r ()) * ∏ p ∈ (r ()).primeFactors, a p
      else 0 := by
    have hr' := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hr).1 ())
    have hs : (r ()).primeFactors ⊆ P := fun p hp ↦
      let hp' := Nat.mem_primeFactors.mp hp
      hcover p hp'.1 ((Nat.le_of_dvd hr'.1 hp'.2.1).trans hr'.2)
    have he (i : Unit) : r i = r () := congrArg r (Subsingleton.elim i ())
    simp only [he]
    rw [scalar_euler_support hr'.1 hs a]
    split <;> simp only [mul_zero]
  rw [Finset.sum_congr rfl hpoint, ← Finset.sum_filter]
  change _ = ∑ r ∈ U, _
  let n (S : Finset ℕ) := ∏ p ∈ S, p
  have hdata (S : Finset ℕ) (hS : S ⊆ Q) : Squarefree (n S) ∧ (n S).primeFactors = S :=
    NumberTheory.PrimeProducts.squarefree_prime_product_primeFactors S
      (fun p hp ↦ hP p (hQ (hS hp)))
  apply Finset.sum_bij (fun S _ (_ : Unit) ↦ n S)
  · intro S hS
    obtain ⟨hS, hn⟩ := Finset.mem_filter.mp hS
    have hs := hdata S (Finset.mem_powerset.mp hS)
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr fun _ ↦
                Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.1.ne_zero, hn⟩,
              by simpa only [Fintype.prod_unique] using hn⟩,
          hs.1, hs.2.symm ▸ Finset.mem_powerset.mp hS⟩
  · intro S hS S' hS' h
    have hh := congrArg Nat.primeFactors (congrFun h ())
    rwa [(hdata S (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)).2,
      (hdata S' (Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1)).2] at hh
  · intro r hr
    obtain ⟨hT, hs, hp⟩ := Finset.mem_filter.mp hr
    refine ⟨(r ()).primeFactors, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hp, ?_⟩, ?_⟩
    · rw [Nat.prod_primeFactors_of_squarefree hs]
      exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hT).1 ())).2
    · funext i
      exact (Nat.prod_primeFactors_of_squarefree hs).trans (congrArg r (Subsingleton.elim () i))
  · intro S hS
    rw [(hdata S (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)).2]

/-- A weighted sum over products of allowed primes equals a signed
correction sum of shifted, one-variable harmonic sums. The correction
box also contains ambient primes excluded from the original products,
which is what cancels their harmonic contributions. -/
public theorem prime_subset_harmonic_sum {P Q : Finset ℕ} (hQ : Q ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    {R : ℕ} (hcover : ∀ p, p.Prime → p ≤ R → p ∈ P) (a : ℕ → ℝ) (f : ℕ → ℝ) :
    let D := Fintype.piFinset (fun _ : ↥P ↦ Fintype.piFinset (fun _ : Unit ↦ Finset.range 3))
    let s (e : ↥P → Unit → ℕ) := ∏ p : ↥P, p.val ^ e p ()
    (∑ S ∈ Q.powerset with (∏ p ∈ S, p) ≤ R, f (∏ p ∈ S, p) * ∏ p ∈ S, a p) =
      ∑ e ∈ D,
        (∏ p : ↥P,
            squarefreeEulerCorrection (1 / (p.val : ℝ))
              (fun _ : Unit ↦ if p.val ∈ Q then a p.val else 0) (e p)) *
          ∑ b ∈ Finset.Icc 1 R with s e * b ≤ R, f (s e * b) / (b : ℝ) := by
  intro D s
  rw [scalar_prime_subset_sum hQ hP hcover a f, squarefree_euler_harmonic_sum hP hcover]
  refine Finset.sum_congr rfl fun e _ ↦ congrArg (_ * ·) ?_
  apply Finset.sum_bij (fun b _ ↦ b ())
  · intro b hb
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp (Finset.mem_filter.mp hb).1 (), ?_⟩
    simpa only [Fintype.prod_unique] using (Finset.mem_filter.mp hb).2
  · intro b _ b' _ h
    funext i
    cases i
    exact h
  · intro b hb
    refine
      ⟨fun _ ↦ b,
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ ↦ (Finset.mem_filter.mp hb).1), ?_⟩,
        rfl⟩
    simpa only [Fintype.prod_unique] using (Finset.mem_filter.mp hb).2
  · intro b _
    rw [Fintype.prod_unique]

/-- Apply the one-variable harmonic expansion to the frozen prime-hit
profile. The sampled tuple varies along the hit coordinate, with its
other coordinates given by the retained assignment. The original slope
excludes its prime divisors from the reciprocal-totient weight. -/
public theorem maynard_hit_frozen_harmonic_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q V : Finset ℕ} (hQ : Q ⊆ P) (hP : ∀ p ∈ P, p.Prime) {L : ℕ}
    (hcover : ∀ p, p.Prime → p ≤ L → p ∈ P) (R A : ℕ) (m : ι) (a : ↥V → Option ι) :
    let D := Fintype.piFinset (fun _ : ↥P ↦ Fintype.piFinset (fun _ : Unit ↦ Finset.range 3))
    let s (e : ↥P → Unit → ℕ) := ∏ p : ↥P, p.val ^ e p ()
    let w (p : ℕ) : ℝ := if p ∣ A then 0 else 1 / ((p : ℝ) - 1)
    let F (n : ℕ) :=
      maynardLogSample R
        (fun i ↦ primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m) i * if m = i then n else 1)
    (∑ U ∈ Q.powerset with (∏ p ∈ U, p) ≤ L, (∏ p ∈ U, w p) * F (∏ p ∈ U, p)) =
      ∑ e ∈ D,
        (∏ p : ↥P,
            squarefreeEulerCorrection (1 / (p.val : ℝ))
              (fun _ : Unit ↦ if p.val ∈ Q then w p.val else 0) (e p)) *
          ∑ b ∈ Finset.Icc 1 L with s e * b ≤ L, F (s e * b) / (b : ℝ) := by
  intro D s w F
  calc
    _ = ∑ U ∈ Q.powerset with (∏ p ∈ U, p) ≤ L, F (∏ p ∈ U, p) * ∏ p ∈ U, w p :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = _ := prime_subset_harmonic_sum hQ hP hcover w F

/-- The signed corrections in the frozen prime-hit expansion have
total mass equal to the finite product of the factors for excluded
primes. For an allowed prime coprime to the slope, the local factor
is exactly one because its weight is `1 / (p - 1)`. -/
public theorem maynard_hit_correction_mass {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (A : ℕ) :
    let D := Fintype.piFinset (fun _ : ↥P ↦ Fintype.piFinset (fun _ : Unit ↦ Finset.range 3))
    let w (p : ℕ) : ℝ := if p ∣ A then 0 else 1 / ((p : ℝ) - 1)
    (∑ e ∈ D,
        ∏ p : ↥P,
          squarefreeEulerCorrection (1 / (p.val : ℝ))
            (fun _ : Unit ↦ if p.val ∈ Q then w p.val else 0) (e p)) =
      ∏ p ∈ P, if p ∈ Q ∧ ¬p ∣ A then 1 else 1 - 1 / (p : ℝ) := by
  intro D w
  rw [← Finset.prod_univ_sum, ←
    Finset.prod_coe_sort P (fun p ↦ if p ∈ Q ∧ ¬p ∣ A then (1 : ℝ) else 1 - 1 / (p : ℝ))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [squarefree_euler_correction_mass, Fintype.sum_unique]
  simp only [Fintype.card_unique, pow_one]
  by_cases h : p.val ∈ Q
  · by_cases hd : p.val ∣ A
    · simp only [w, h, hd, ite_true, not_true_eq_false, and_false, ite_false, add_zero, one_mul]
    · simp only [w, h, hd, ite_true, ite_false, not_false_eq_true, and_true]
      have hp : (1 : ℝ) < p.val := Nat.one_lt_cast.mpr (hP p.val p.property).one_lt
      let x : ℝ := p.val
      have h₀ : x ≠ 0 := (zero_lt_one.trans hp).ne'
      have h₁ : x - 1 ≠ 0 := (sub_pos.mpr hp).ne'
      have hl : 1 + 1 / (x - 1) = x / (x - 1) := by
        calc
          _ = (x - 1) / (x - 1) + 1 / (x - 1) := by rw [div_self h₁]
          _ = _ := by rw [← add_div, sub_add_cancel]
      have hr : 1 - 1 / x = (x - 1) / x := by
        calc
          _ = x / x - 1 / x := by rw [div_self h₀]
          _ = _ := by rw [← sub_div]
      change (1 + 1 / (x - 1)) * (1 - 1 / x) = 1
      rw [hl, hr, div_mul_div_comm, mul_comm (x - 1) x, div_self (mul_ne_zero h₀ h₁)]
  · simp only [h, ite_false, false_and, add_zero, one_mul]

/-- Replace the true normalized prime-hit fibre by a finite sum of
shifted harmonic samples, for a fixed retained set and assignment.
The error is the aggregate movement bound, with a single factor of
logarithmic size from the omitted cutoff. -/
public theorem maynard_hit_harmonic_sum_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (A B : ι → ℕ) (m : ι),
          (∀ i, (A i).Coprime (B i)) →
            ∀ {W R : ℕ} {P V M : Finset ℕ},
              1 < R →
                (∀ p ∈ P, p.Prime ∧ W.Coprime p ∧ 2 * Fintype.card ι < p) →
                  V ⊆ P →
                    (∏ p ∈ V, p) ≤ R →
                      P ⊆ M →
                        (∀ p ∈ M, p.Prime) →
                          (∀ p, p.Prime → p ≤ R / (∏ q ∈ V, q) → p ∈ M) →
                            ∀ {a : ↥V → Option ι},
                              a ∈ maynardHitAssignments A B m V →
                                let Q := P \ V
                                let ω := affineSieveRootCount Finset.univ A B
                                let D := affineRootBadProduct Finset.univ A B
                                let L := R / (∏ p ∈ V, p)
                                let T := Q.powerset.filter fun U ↦ (∏ p ∈ U, p) ≤ L
                                let n (U : Finset ℕ) := ∏ p ∈ V ∪ U, p
                                let S (U : Finset ℕ) :=
                                  (maynardAffineInput A B W R).filter fun r ↦
                                    (∏ i, r i) = n U ∧ maynardHitRestriction A B m V r = a
                                let g (U : Finset ℕ) (r : ι → ℕ) :=
                                  maynardHitSeedWeight A B m P V r / (sieveLocalDenom ω (n U) : ℝ)
                                let F (n : ℕ) :=
                                  maynardLogSample R
                                    (fun i ↦
                                      primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m) i *
                                        if m = i then n else 1)
                                let ρ :=
                                  ∏ p ∈ V, ((p : ℝ) / affinePrimeFactor (A m) p) / ((p : ℝ) - ω p)
                                let E :=
                                  Fintype.piFinset
                                    (fun _ : ↥M ↦ Fintype.piFinset (fun _ : Unit ↦ Finset.range 3))
                                let s (e : ↥M → Unit → ℕ) := ∏ p : ↥M, p.val ^ e p ()
                                let w (p : ℕ) : ℝ := if p ∣ A m then 0 else 1 / ((p : ℝ) - 1)
                                let c (e : ↥M → Unit → ℕ) :=
                                  ∏ p : ↥M,
                                    squarefreeEulerCorrection (1 / (p.val : ℝ))
                                      (fun _ : Unit ↦ if p.val ∈ Q then w p.val else 0) (e p)
                                |(∑ U ∈ T, ∑ r ∈ S U, g U r * maynardLogSample R r) -
                                      ρ *
                                        ∑ e ∈ E,
                                          c e *
                                            ∑ b ∈ Finset.Icc 1 L with s e * b ≤ L,
                                              F (s e * b) / (b : ℝ)| ≤
                                  C / Real.log R * ρ *
                                    (1 + ∑ p ∈ Q with p ∣ D, Real.log p / (p : ℝ)) *
                                    (1 + Real.log L) := by
  obtain ⟨C, hC, h⟩ := maynard_hit_freeze_sum_le (ι := ι)
  refine ⟨C, hC, ?_⟩
  intro A B m hAB W R P V M hR hP hV hVR hPM hM hcover a ha Q ω D L T n S g F ρ E s w c
  have hQ : Q ⊆ M := Finset.sdiff_subset.trans hPM
  have he :
    (∑ U ∈ T, (∏ p ∈ U, w p) * F (∏ p ∈ U, p)) =
      ∑ e ∈ E, c e * ∑ b ∈ Finset.Icc 1 L with s e * b ≤ L, F (s e * b) / (b : ℝ) :=
    maynard_hit_frozen_harmonic_sum hQ hM hcover R (A m) m a
  rw [← he, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [← mul_assoc]
  exact h A B m hAB hR hP hV hVR ha

/-- Vary the logarithm of the multiplier in the hit coordinate of a
fixed retained tuple. The other logarithmic coordinates stay fixed,
and `R` supplies the common normalization scale. -/
@[expose]
public noncomputable def maynardHitLogSlice {ι : Type*} [Fintype ι] [DecidableEq ι] (R : ℕ) (m : ι)
    (r : ι → ℕ) (t : ℝ) : ℝ :=
  maynardProfile fun i ↦ Real.log (r i) / Real.log R + (if m = i then t / Real.log R else 0)

/-- Sampling the hit slice at the logarithm of a positive multiplier
is the usual profile sample after multiplying just the hit coordinate. -/
private theorem hit_sample_log_slice {ι : Type*} [Fintype ι] [DecidableEq ι] (R : ℕ) (m : ι)
    (r : ι → ℕ) (hr : ∀ i, 0 < r i) {b : ℕ} (hb : 0 < b) :
    maynardHitLogSlice R m r (Real.log b) =
      maynardLogSample R (fun i ↦ r i * if m = i then b else 1) := by
  unfold maynardHitLogSlice maynardLogSample
  congr 1
  funext i
  by_cases hi : m = i
  · simp only [ite_eq_left hi, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (hr i).ne') (Nat.cast_ne_zero.mpr hb.ne'), add_div]
  · simp only [ite_eq_right hi, add_zero, mul_one]

/-- The hit slice has absolute value at most one on nonnegative inputs.
The orthant Lipschitz bound scales by the inverse sieve logarithm. -/
private theorem hit_log_slice_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] {K : NNReal}
    (hK : LipschitzOnWith K (maynardProfile (ι := ι)) (Set.Ici 0 : Set (ι → ℝ))) {R : ℕ}
    (hR : 1 < R) (m : ι) (r : ι → ℕ) :
    let H : NNReal := ⟨Real.log R, Real.log_natCast_nonneg R⟩
    LipschitzOnWith (K / H) (maynardHitLogSlice R m r) (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → |maynardHitLogSlice R m r t| ≤ 1 := by
  intro H
  let z (t : ℝ) (i : ι) := Real.log (r i) / Real.log R + (if m = i then t / Real.log R else 0)
  have hlog := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have hz (t : ℝ) (ht : 0 ≤ t) : z t ∈ Set.Ici 0 := by
    intro i
    refine add_nonneg (div_nonneg (Real.log_natCast_nonneg _) hlog.le) ?_
    split
    · exact div_nonneg ht hlog.le
    · exact le_rfl
  refine ⟨lipschitzOnWith_iff_norm_sub_le.mpr ?_, fun t ht ↦ maynard_profile_abs_le (hz t ht)⟩
  intro t ht s hs
  have hd : ‖z t - z s‖ ≤ ‖t - s‖ / Real.log R := by
    refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hlog.le)).mpr fun i ↦ ?_
    change ‖z t i - z s i‖ ≤ _
    dsimp only [z]
    rw [add_sub_add_left_eq_sub]
    by_cases hi : m = i
    · rw [ite_eq_left hi, ite_eq_left hi, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hlog,
        Real.norm_eq_abs]
    · rw [ite_eq_right hi, ite_eq_right hi, sub_self, norm_zero]
      exact div_nonneg (norm_nonneg _) hlog.le
  have h := lipschitzOnWith_iff_norm_sub_le.mp hK (hz t ht) (hz s hs)
  change ‖maynardProfile (z t) - maynardProfile (z s)‖ ≤ _
  rw [NNReal.coe_div, div_mul_eq_mul_div, mul_div_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg)

/-- A shifted harmonic summand of the prime-hit main term approximates
the integral of the hit slice up to the common logarithmic cutoff.
The bound is uniform in the retained tuple and the shift. -/
public theorem maynard_hit_log_harmonic_integral {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K : NNReal,
      ∀ {R : ℕ},
        1 < R →
          ∀ (m : ι) (r : ι → ℕ),
            (∀ i, 0 < r i) →
              ∀ {d L : ℕ},
                0 < d →
                  0 < L →
                  |(∑ b ∈ Finset.Icc 1 L with d * b ≤ L,
                          maynardLogSample R (fun i ↦ r i * if m = i then d * b else 1) / (b : ℝ)) -
                        ∫ t in 0..Real.log L, maynardHitLogSlice R m r t| ≤
                    2 + Real.log d + (K : ℝ) / Real.log R * (1 + Real.log L) := by
  obtain ⟨K, hK⟩ := maynard_profile_lipschitz_nonneg (ι := ι)
  refine ⟨K, ?_⟩
  intro R hR m r hr d L hd hL
  obtain ⟨hlip, hb⟩ := hit_log_slice_bounds hK hR m r
  let H : NNReal := ⟨Real.log R, Real.log_natCast_nonneg R⟩
  have hlip' : LipschitzOnWith (K / H) (maynardHitLogSlice R m r) (Set.Ici 0) := hlip
  have hcoe : ((K / H : NNReal) : ℝ) = (K : ℝ) / Real.log R := NNReal.coe_div _ _
  have he := Arithmetic.log_harmonic_cutoff_integral zero_le_one hlip' hb hd hL
  rw [one_mul, hcoe] at he
  have heq :
    (∑ b ∈ Finset.Icc 1 L with d * b ≤ L,
        maynardHitLogSlice R m r (Real.log ((d * b : ℕ) : ℝ)) / (b : ℝ)) =
      ∑ b ∈ Finset.Icc 1 L with d * b ≤ L,
        maynardLogSample R (fun i ↦ r i * if m = i then d * b else 1) / (b : ℝ) := by
    refine Finset.sum_congr rfl fun b hb' ↦ ?_
    rw [hit_sample_log_slice R m r hr
        (Nat.mul_pos hd (Finset.mem_Icc.mp (Finset.mem_filter.mp hb').1).1)]
  rwa [heq] at he

/-- Compare the frozen prime-hit main term with the hit-slice integral
times its finite Euler product. The remaining error is a weighted sum
over the signed corrections, charged by the absolute coefficient and
the logarithm of the correction product. -/
public theorem maynard_hit_frozen_integral {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K : NNReal,
      ∀ {P Q V : Finset ℕ},
        Q ⊆ P →
          (∀ p ∈ P, p.Prime) →
            (∀ p ∈ V, p.Prime) →
              ∀ {L : ℕ},
                0 < L →
                  (∀ p, p.Prime → p ≤ L → p ∈ P) →
                    ∀ {R : ℕ},
                      1 < R →
                        ∀ (A : ℕ) (m : ι) (a : ↥V → Option ι),
                          let D :=
                            Fintype.piFinset
                              (fun _ : ↥P ↦ Fintype.piFinset (fun _ : Unit ↦ Finset.range 3))
                          let s (e : ↥P → Unit → ℕ) := ∏ p : ↥P, p.val ^ e p ()
                          let w (p : ℕ) : ℝ := if p ∣ A then 0 else 1 / ((p : ℝ) - 1)
                          let c (e : ↥P → Unit → ℕ) :=
                            ∏ p : ↥P,
                              squarefreeEulerCorrection (1 / (p.val : ℝ))
                                (fun _ : Unit ↦ if p.val ∈ Q then w p.val else 0) (e p)
                          let J := ∏ p ∈ P, if p ∈ Q ∧ ¬p ∣ A then (1 : ℝ) else 1 - 1 / (p : ℝ)
                          let r := primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m)
                          let F (n : ℕ) := maynardLogSample R (fun i ↦ r i * if m = i then n else 1)
                          |(∑ U ∈ Q.powerset with (∏ p ∈ U, p) ≤ L,
                                  (∏ p ∈ U, w p) * F (∏ p ∈ U, p)) -
                                J * ∫ t in 0..Real.log L, maynardHitLogSlice R m r t| ≤
                            ∑ e ∈ D,
                              |c e| *
                                (2 + Real.log (s e) + (K : ℝ) / Real.log R * (1 + Real.log L)) := by
  obtain ⟨K, hK⟩ := maynard_hit_log_harmonic_integral (ι := ι)
  refine ⟨K, ?_⟩
  intro P Q V hQ hP hV L hL hcover R hR A m a D s w c J r F
  let I := ∫ t in 0..Real.log L, maynardHitLogSlice R m r t
  let H (e : ↥P → Unit → ℕ) := ∑ b ∈ Finset.Icc 1 L with s e * b ≤ L, F (s e * b) / (b : ℝ)
  have he :
    (∑ U ∈ Q.powerset with (∏ p ∈ U, p) ≤ L, (∏ p ∈ U, w p) * F (∏ p ∈ U, p)) =
      ∑ e ∈ D, c e * H e :=
    maynard_hit_frozen_harmonic_sum hQ hP hcover R A m a
  have hJ : (∑ e ∈ D, c e) = J := maynard_hit_correction_mass hP A
  have hr (i : ι) : 0 < r i := by
    dsimp only [r, primeAssignmentTuple]
    exact Finset.prod_pos fun p _ ↦ (hV p.val p.property).pos
  have hp (e : ↥P → Unit → ℕ) : 0 < s e :=
    Finset.prod_pos fun p _ ↦ pow_pos (hP p.val p.property).pos _
  change |(∑ U ∈ Q.powerset with (∏ p ∈ U, p) ≤ L, (∏ p ∈ U, w p) * F (∏ p ∈ U, p)) - J * I| ≤ _
  rw [he, ← hJ, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hK hR m r hr (hp e) hL) (abs_nonneg _)

end PseudoPrime.AnalyticNumberTheory.AGP
