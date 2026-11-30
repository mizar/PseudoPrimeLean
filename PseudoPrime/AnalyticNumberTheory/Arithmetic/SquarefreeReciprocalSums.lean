/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Harmonic.Bounds
public import PseudoPrime.NumberTheory.TotientProductBounds
import PseudoPrime.NumberTheory.PrimeProducts
public import Mathlib.Tactic

/-! # Reciprocal sums over squarefree integers

Finite reciprocal-sum comparisons for squarefree integers and coprimality.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/--
Inputs: a cutoff `z` and a nonzero modulus `Q`.

Claim: the reciprocal sum over positive squarefree integers at most `z` is
bounded by the reciprocal sum over those also coprime to `Q`, multiplied by
`∏_{p ∣ Q} (1 + 1/p)`.

Proof: send each squarefree integer `m` to its quotient by `gcd m Q` and the
prime factors of that gcd. This map is injective, its first coordinate is
squarefree and coprime to `Q`, and the ambient product sum factors by
`Finset.prod_one_add`.

Role: converts the unrestricted squarefree reciprocal lower bound into a
lower bound for the range coprime to `Q`.
-/
theorem squarefree_recip_sum_le_factor_mul_coprime (z Q : ℕ) (hQ : Q ≠ 0) :
    (∑ m ∈ (Finset.range (z + 1)).filter Squarefree, 1 / (m : ℝ)) ≤
      (∑ n ∈ (Finset.range (z + 1)).filter (fun n : ℕ => Squarefree n ∧ Nat.Coprime n Q),
          1 / (n : ℝ)) *
        ∏ p ∈ Q.primeFactors, (1 + (p : ℝ)⁻¹) := by
  classical
  let A : Finset ℕ := (Finset.range (z + 1)).filter Squarefree
  let B : Finset ℕ := (Finset.range (z + 1)).filter (fun n : ℕ => Squarefree n ∧ Nat.Coprime n Q)
  let T : Finset (Finset ℕ) := Q.primeFactors.powerset
  let F : ℕ → ℕ × Finset ℕ := fun m => (m / Nat.gcd m Q, (Nat.gcd m Q).primeFactors)
  let w : ℕ × Finset ℕ → ℝ := fun x => (x.1 : ℝ)⁻¹ * ∏ p ∈ x.2, (p : ℝ)⁻¹
  have hFmem : ∀ m ∈ A, F m ∈ B ×ˢ T := by
    intro m hm
    have hmSq : Squarefree m := (Finset.mem_filter.mp hm).2
    have hdvdm : Nat.gcd m Q ∣ m := Nat.gcd_dvd_left m Q
    have hdvdQ : Nat.gcd m Q ∣ Q := Nat.gcd_dvd_right m Q
    have hdsq : Squarefree (Nat.gcd m Q) := hmSq.squarefree_of_dvd hdvdm
    have hnsq : Squarefree (m / Nat.gcd m Q) := hmSq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdvdm)
    have hncop : Nat.Coprime (m / Nat.gcd m Q) Q := Nat.coprime_div_gcd_of_squarefree hmSq
    have hmlt : m < z + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    have hnle : m / Nat.gcd m Q ≤ z := by
      exact le_trans (Nat.div_le_self m (Nat.gcd m Q)) (Nat.le_of_lt_succ hmlt)
    have hBn : m / Nat.gcd m Q ∈ B := by
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_of_le_of_lt hnle (Nat.lt_succ_self z)), ⟨hnsq, hncop⟩⟩
    have hT : (Nat.gcd m Q).primeFactors ∈ T := by
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvdQ hQ)
    exact Finset.mem_product.mpr (by simpa only [B, T, F] using And.intro hBn hT)
  have hFinj : Set.InjOn F A := by
    intro m hm m' hm' hpair
    have hmSq : Squarefree m := (Finset.mem_filter.mp hm).2
    have hm'Sq : Squarefree m' := (Finset.mem_filter.mp hm').2
    have hdSq : Squarefree (Nat.gcd m Q) := hmSq.squarefree_of_dvd (Nat.gcd_dvd_left m Q)
    have hd'Sq : Squarefree (Nat.gcd m' Q) := hm'Sq.squarefree_of_dvd (Nat.gcd_dvd_left m' Q)
    have hfirst : m / Nat.gcd m Q = m' / Nat.gcd m' Q := congrArg Prod.fst hpair
    have hsecond : (Nat.gcd m Q).primeFactors = (Nat.gcd m' Q).primeFactors :=
      congrArg Prod.snd hpair
    have hdiv : Nat.gcd m Q = Nat.gcd m' Q := by
      calc
        Nat.gcd m Q = ∏ p ∈ (Nat.gcd m Q).primeFactors, p :=
          (Nat.prod_primeFactors_of_squarefree hdSq).symm
        _ = ∏ p ∈ (Nat.gcd m' Q).primeFactors, p := by rw [hsecond]
        _ = Nat.gcd m' Q := Nat.prod_primeFactors_of_squarefree hd'Sq
    calc
      m = (m / Nat.gcd m Q) * Nat.gcd m Q := (Nat.div_mul_cancel (Nat.gcd_dvd_left m Q)).symm
      _ = (m' / Nat.gcd m' Q) * Nat.gcd m' Q := by rw [hfirst, hdiv]
      _ = m' := Nat.div_mul_cancel (Nat.gcd_dvd_left m' Q)
  have hweight : ∀ m ∈ A, w (F m) = 1 / (m : ℝ) := by
    intro m hm
    have hmSq : Squarefree m := (Finset.mem_filter.mp hm).2
    let d : ℕ := Nat.gcd m Q
    let n : ℕ := m / d
    have hdsq : Squarefree d := by
      simpa only [d] using hmSq.squarefree_of_dvd (Nat.gcd_dvd_left m Q)
    have hnSq : Squarefree n := by
      simpa only [n, d] using hmSq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m Q))
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hnSq.ne_zero
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdsq.ne_zero
    have hprod : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
      calc
        (∏ p ∈ d.primeFactors, (p : ℝ)) = ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) :=
          (Nat.cast_prod _ _).symm
        _ = (d : ℝ) := congrArg (fun x : ℕ => (x : ℝ)) (Nat.prod_primeFactors_of_squarefree hdsq)
    have hfac : m = n * d := by
      simpa only [n, d] using (Nat.div_mul_cancel (Nat.gcd_dvd_left m Q)).symm
    dsimp only [w, F]
    change (n : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (p : ℝ)⁻¹ = 1 / (m : ℝ)
    rw [Finset.prod_inv_distrib, hprod, hfac, Nat.cast_mul]
    field_simp [hnR, hdR]
  have himage_subset : A.image F ⊆ B ×ˢ T := Finset.image_subset_iff.mpr hFmem
  have hsum_image : (∑ m ∈ A, 1 / (m : ℝ)) = ∑ x ∈ A.image F, w x := by
    calc
      _ = ∑ m ∈ A, w (F m) := by
        apply Finset.sum_congr rfl
        intro m hm
        exact (hweight m hm).symm
      _ = ∑ x ∈ A.image F, w x := (Finset.sum_image hFinj).symm
  have hnonneg : ∀ x ∈ B ×ˢ T, x ∉ A.image F → 0 ≤ w x := by
    intro x hx _
    exact
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg x.1))
        (Finset.prod_nonneg fun p hp => inv_nonneg.mpr (Nat.cast_nonneg p))
  have hsum_subset : (∑ x ∈ A.image F, w x) ≤ ∑ x ∈ B ×ˢ T, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg himage_subset hnonneg
  have hsum_product :
    (∑ x ∈ B ×ˢ T, w x) = (∑ n ∈ B, 1 / (n : ℝ)) * ∏ p ∈ Q.primeFactors, (1 + (p : ℝ)⁻¹) := by
    rw [Finset.sum_product]
    simp only [w]
    calc
      _ = ∑ n ∈ B, ((n : ℝ)⁻¹ * ∑ t ∈ T, ∏ p ∈ t, (p : ℝ)⁻¹) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact (Finset.mul_sum T (fun t => ∏ p ∈ t, (p : ℝ)⁻¹) ((n : ℝ)⁻¹)).symm
      _ = (∑ n ∈ B, 1 / (n : ℝ)) * (∑ t ∈ T, ∏ p ∈ t, (p : ℝ)⁻¹) := by
        rw [Finset.sum_mul]
        simp only [one_div]
      _ = (∑ n ∈ B, 1 / (n : ℝ)) * ∏ p ∈ Q.primeFactors, (1 + (p : ℝ)⁻¹) := by
        rw [Finset.prod_one_add]
  rw [hsum_image]
  exact le_trans hsum_subset (le_of_eq hsum_product)

/--
Inputs: a cutoff `z ≥ 1`.

Claim: the sum of reciprocal squares from `1` through `z` is at most `2`.

Proof: bound the tail after `1` by the integral estimate for inverse squares.

Role: controls the square factor in the squarefree reciprocal-sum estimate.
-/
theorem reciprocalSquareSum_Icc_le_two (z : ℕ) (hz : 1 ≤ z) :
    (∑ n ∈ Finset.Icc 1 z, ((n : ℝ) ^ 2)⁻¹) ≤ 2 := by
  have hset : Finset.Icc 1 z = insert 1 (Finset.Ioc 1 z) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [hset, Finset.sum_insert]
  · have htail :=
      sum_Ioc_inv_sq_le_sub (α := ℝ) (by norm_num only : (1 : ℕ) ≠ 0) (by exact_mod_cast hz)
    have htail' : (∑ n ∈ Finset.Ioc 1 z, ((n : ℝ) ^ 2)⁻¹) ≤ 1 := by
      have hnonneg : 0 ≤ ((z : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg z)
      norm_num only at htail
      linarith only [htail, hnonneg]
    have hone : (((1 : ℕ) : ℝ) ^ 2)⁻¹ = 1 := by norm_num only
    rw [hone]
    linarith only [htail']
  · simp only [Finset.mem_Ioc, not_and]
    omega

/--
Inputs: a cutoff `z ≥ 1`.

Claim: the reciprocal sum over positive squarefree integers through `z` is at
least half the logarithm of `z + 1`.

Proof: write every positive integer uniquely as a square times a squarefree
integer, bound the reciprocal square sum by `2`, and compare the resulting
product with the harmonic sum.

Role: gives an explicit logarithmic lower bound for squarefree reciprocal sums.
-/
theorem squarefreeReciprocalSum_ge_log_div_two (z : ℕ) (hz : 1 ≤ z) :
    Real.log ((z + 1 : ℕ) : ℝ) / 2 ≤
      ∑ n ∈ (Finset.range (z + 1)).filter (fun n : ℕ => 0 < n ∧ Squarefree n), 1 / (n : ℝ) := by
  let B : Finset ℕ := Finset.Icc 1 z
  let D : Finset ℕ := (Finset.range (z + 1)).filter (fun n : ℕ => 0 < n ∧ Squarefree n)
  have hDmem (a : ℕ) : a ∈ D ↔ 0 < a ∧ Squarefree a ∧ a ≤ z := by
    simp only [D, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨haRange, ⟨hpos, hsq⟩⟩
      exact ⟨hpos, hsq, by omega⟩
    · rintro ⟨hpos, hsq, ha⟩
      exact ⟨by omega, ⟨hpos, hsq⟩⟩
  let X := { n : ℕ // n ∈ B }
  let P (q : ℕ × ℕ) : ℝ := (((q.1 : ℝ) ^ 2)⁻¹) * (q.2 : ℝ)⁻¹
  have hdecomp (x : X) :
    ∃ q : ℕ × ℕ, 0 < q.1 ∧ 0 < q.2 ∧ q.1 ^ 2 * q.2 = x.val ∧ Squarefree q.2 := by
    have hxpos : 0 < x.val := by
      have hx := Finset.mem_Icc.mp x.property
      omega
    obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos hxpos
    exact ⟨(b, a), hb, ha, hab, hsq⟩
  let e : X → ℕ × ℕ := fun x => Classical.choose (hdecomp x)
  have he (x : X) :
    0 < (e x).1 ∧ 0 < (e x).2 ∧ (e x).1 ^ 2 * (e x).2 = x.val ∧ Squarefree (e x).2 :=
    Classical.choose_spec (hdecomp x)
  have hinj : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    have hxrep := (he x).2.2.1
    have hyrep := (he y).2.2.1
    rw [hxy] at hxrep
    exact hxrep.symm.trans hyrep
  have himage : Finset.image e Finset.univ ⊆ B ×ˢ D := by
    intro q hq
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hq
    have hxB : 1 ≤ x.val ∧ x.val ≤ z := by simpa only [B, Finset.mem_Icc] using x.property
    have hb_le : (e x).1 ≤ x.val := by
      have hbSq : (e x).1 ≤ (e x).1 ^ 2 := by
        simpa only [pow_two] using (Nat.le_mul_of_pos_right (m := (e x).1) (e x).1 (he x).1)
      calc
        (e x).1 ≤ (e x).1 ^ 2 := hbSq
        _ ≤ (e x).1 ^ 2 * (e x).2 := Nat.le_mul_of_pos_right (m := (e x).2) ((e x).1 ^ 2) (he x).2.1
        _ = x.val := (he x).2.2.1
    have ha_le : (e x).2 ≤ x.val := by
      calc
        (e x).2 ≤ (e x).1 ^ 2 * (e x).2 :=
          Nat.le_mul_of_pos_left (n := (e x).1 ^ 2) (e x).2 (Nat.pow_pos (he x).1)
        _ = x.val := (he x).2.2.1
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (he x).1, le_trans hb_le hxB.2⟩
    · exact (hDmem (e x).2).2 ⟨he x |>.2.1, he x |>.2.2.2, le_trans ha_le hxB.2⟩
  have hterm (x : X) : 1 / (x.val : ℝ) ≤ P (e x) := by
    have hcast : (x.val : ℝ) = ((e x).1 : ℝ) ^ 2 * ((e x).2 : ℝ) := by
      exact_mod_cast (he x).2.2.1.symm
    rw [hcast]
    dsimp only [P]
    have hbR : 0 < ((e x).1 : ℝ) := by exact_mod_cast (he x).1
    have haR : 0 < ((e x).2 : ℝ) := by exact_mod_cast (he x).2.1
    have hbr : ((e x).1 : ℝ) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hbR)
    have har : ((e x).2 : ℝ) ≠ 0 := ne_of_gt haR
    field_simp [hbr, har]
    norm_num only
  have hsumBound : (∑ x : X, 1 / (x.val : ℝ)) ≤ ∑ q ∈ B ×ˢ D, P q := by
    exact
      Finset.sum_le_sum_of_injOn e (fun x hx y hy hxy => hinj hxy) himage (fun x hx => hterm x)
        (fun q hq hnot => by
          dsimp only [P]
          exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hsumProduct : (∑ q ∈ B ×ˢ D, P q) = (∑ b ∈ B, ((b : ℝ) ^ 2)⁻¹) * (∑ a ∈ D, (a : ℝ)⁻¹) := by
    unfold P
    rw [Finset.sum_product]
    change (∑ b ∈ B, ∑ a ∈ D, (((b : ℝ) ^ 2)⁻¹) * (a : ℝ)⁻¹) = _
    rw [← Finset.sum_mul_sum]
  have hsource : (∑ x : X, 1 / (x.val : ℝ)) = ∑ n ∈ B, 1 / (n : ℝ) := by
    exact Finset.sum_coe_sort B (fun n => 1 / (n : ℝ))
  have hsqsum := reciprocalSquareSum_Icc_le_two z hz
  have hbound : (∑ n ∈ B, 1 / (n : ℝ)) ≤ 2 * (∑ a ∈ D, (a : ℝ)⁻¹) := by
    rw [hsource, hsumProduct] at hsumBound
    have hsqsum' : (∑ b ∈ B, ((b : ℝ) ^ 2)⁻¹) ≤ 2 := by simpa only [B] using hsqsum
    have hDnonneg : 0 ≤ ∑ a ∈ D, (a : ℝ)⁻¹ := by
      apply Finset.sum_nonneg
      intro a ha
      exact inv_nonneg.mpr (Nat.cast_nonneg a)
    exact le_trans hsumBound (mul_le_mul_of_nonneg_right hsqsum' hDnonneg)
  have hsumCast : (harmonic z : ℝ) = ∑ n ∈ Finset.Icc 1 z, (n : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    calc
      ((∑ n ∈ Finset.Icc 1 z, (n : ℚ)⁻¹ : ℚ) : ℝ) = ∑ n ∈ Finset.Icc 1 z, (((n : ℚ)⁻¹ : ℚ) : ℝ) :=
        map_sum (algebraMap ℚ ℝ) (fun n : ℕ => (n : ℚ)⁻¹) (Finset.Icc 1 z)
      _ = ∑ n ∈ Finset.Icc 1 z, (n : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [Rat.cast_inv]
        exact congrArg (fun x : ℝ => x⁻¹) (by norm_cast)
  have hlog : Real.log ((z + 1 : ℕ) : ℝ) ≤ ∑ n ∈ B, 1 / (n : ℝ) := by
    simpa only [B, one_div] using (le_trans (log_add_one_le_harmonic z) (le_of_eq hsumCast))
  change Real.log ((z + 1 : ℕ) : ℝ) / 2 ≤ ∑ n ∈ D, 1 / (n : ℝ)
  have hfinal := le_trans hlog hbound
  have hDinv : (∑ a ∈ D, (a : ℝ)⁻¹) = ∑ n ∈ D, 1 / (n : ℝ) := by
    apply Finset.sum_congr rfl
    intro a ha
    simp only [one_div]
  rw [← hDinv]
  linarith only [hfinal]

/--
Inputs: a cutoff `z`, a positive modulus `Q`, and `z ≥ 1`.

Claim: the reciprocal sum over positive squarefree integers at most `z` and
coprime to `Q` is at least `φ(Q)/Q` times `log(z + 1)/2`.

Proof: compare the unrestricted squarefree sum with the coprime sum using the
gcd factorization, bound its Euler factor by `Q/φ(Q)`, and use the logarithmic
lower bound for the unrestricted sum.

Role: supplies a lower bound for the reciprocal sum with primes dividing `Q`
removed.
-/
theorem totient_log_le_squarefree_coprime_recip_sum (z Q : ℕ) (hQ : 0 < Q) (hz : 1 ≤ z) :
    (Nat.totient Q : ℝ) / (Q : ℝ) * (Real.log ((z + 1 : ℕ) : ℝ) / 2) ≤
      ∑ n ∈ (Finset.range (z + 1)).filter (fun n : ℕ => 0 < n ∧ Squarefree n ∧ Nat.Coprime n Q),
        1 / (n : ℝ) := by
  let A : Finset ℕ := (Finset.range (z + 1)).filter Squarefree
  let D : Finset ℕ := (Finset.range (z + 1)).filter (fun n : ℕ => 0 < n ∧ Squarefree n)
  let B : Finset ℕ := (Finset.range (z + 1)).filter (fun n : ℕ => Squarefree n ∧ Nat.Coprime n Q)
  let E : Finset ℕ :=
    (Finset.range (z + 1)).filter (fun n : ℕ => 0 < n ∧ Squarefree n ∧ Nat.Coprime n Q)
  have hAeq : A = D := by
    ext n
    simp only [A, D, Finset.mem_filter]
    constructor
    · rintro ⟨hn, hsq⟩
      exact ⟨hn, Nat.pos_of_ne_zero hsq.ne_zero, hsq⟩
    · rintro ⟨hn, _, hsq⟩
      exact ⟨hn, hsq⟩
  have hBeq : B = E := by
    ext n
    simp only [B, E, Finset.mem_filter]
    constructor
    · rintro ⟨hn, hsq, hcop⟩
      exact ⟨hn, Nat.pos_of_ne_zero hsq.ne_zero, hsq, hcop⟩
    · rintro ⟨hn, _, hsq, hcop⟩
      exact ⟨hn, hsq, hcop⟩
  let S := ∑ m ∈ A, 1 / (m : ℝ)
  let R := ∑ n ∈ B, 1 / (n : ℝ)
  let ratio : ℝ := (Q : ℝ) / (Nat.totient Q : ℝ)
  have hfull : Real.log ((z + 1 : ℕ) : ℝ) / 2 ≤ S := by
    change Real.log ((z + 1 : ℕ) : ℝ) / 2 ≤ ∑ n ∈ A, 1 / (n : ℝ)
    rw [hAeq]
    exact squarefreeReciprocalSum_ge_log_div_two z hz
  have hsumBound : S ≤ R * ∏ p ∈ Q.primeFactors, (1 + (p : ℝ)⁻¹) := by
    simpa only [S, R, A, B] using squarefree_recip_sum_le_factor_mul_coprime z Q (Nat.ne_of_gt hQ)
  have hRnonneg : 0 ≤ R := by
    dsimp only [R, B]
    exact Finset.sum_nonneg fun n hn => one_div_nonneg.mpr (Nat.cast_nonneg n)
  have hQR : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hphi : 0 < (Nat.totient Q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hprod : ∏ p ∈ Q.primeFactors, (1 + (p : ℝ)⁻¹) ≤ ratio := by
    simpa only [ratio] using
      PseudoPrime.NumberTheory.TotientProductBounds.primeFactor_prod_one_add_inv_le_totient hQ
  have hscaled : Real.log ((z + 1 : ℕ) : ℝ) / 2 ≤ R * ratio := by
    calc
      _ ≤ S := hfull
      _ ≤ R * ∏ p ∈ Q.primeFactors, (1 + (p : ℝ)⁻¹) := hsumBound
      _ ≤ R * ratio := mul_le_mul_of_nonneg_left hprod hRnonneg
  have hmul := mul_le_mul_of_nonneg_left hscaled (div_nonneg (le_of_lt hphi) (le_of_lt hQR))
  have hcancel : (Nat.totient Q : ℝ) / (Q : ℝ) * (R * ratio) = R := by
    dsimp only [ratio]
    field_simp [ne_of_gt hQR, ne_of_gt hphi]
  calc
    (Nat.totient Q : ℝ) / (Q : ℝ) * (Real.log ((z + 1 : ℕ) : ℝ) / 2) ≤
        (Nat.totient Q : ℝ) / (Q : ℝ) * (R * ratio) :=
      hmul
    _ = R := hcancel
    _ =
        ∑ n ∈ (Finset.range (z + 1)).filter (fun n : ℕ => 0 < n ∧ Squarefree n ∧ Nat.Coprime n Q),
          1 / (n : ℝ) :=
      by
      dsimp only [R]
      rw [hBeq]

/--
Inputs: cutoffs `Z`, `Q` with `0 < Q` and `Q ≤ Z`.

Claim: the squarefree reciprocal-totient sum up to `⌊Z/Q⌋`, over terms
coprime to `Q`, weighted by `Q/φ(Q)`, is at least `log(Z/Q)/2`.

Proof: replace each reciprocal `1/r` in the preceding squarefree lower bound
by the larger `1/φ(r)`, then compare `Z/Q` with `⌊Z/Q⌋ + 1`.

Role: provides the `log(Z/Q)` gain in the pre-sifted large-sieve estimate.
-/
theorem log_le_squarefree_coprime_inv_totient_sum (z Q : ℕ) (hQ : 0 < Q) (hz : 1 ≤ z) :
    Real.log ((z + 1 : ℕ) : ℝ) / 2 ≤
      (Q : ℝ) / (Nat.totient Q : ℝ) *
        ∑ r ∈ (Finset.range (z + 1)).filter (fun r : ℕ => 0 < r ∧ Squarefree r ∧ Nat.Coprime r Q),
          1 / (Nat.totient r : ℝ) := by
  let S : Finset ℕ :=
    (Finset.range (z + 1)).filter (fun r : ℕ => 0 < r ∧ Squarefree r ∧ Nat.Coprime r Q)
  have hbase :
    (Nat.totient Q : ℝ) / (Q : ℝ) * (Real.log ((z + 1 : ℕ) : ℝ) / 2) ≤ ∑ r ∈ S, 1 / (r : ℝ) := by
    simpa only [S] using totient_log_le_squarefree_coprime_recip_sum z Q hQ hz
  have hsum : ∑ r ∈ S, 1 / (r : ℝ) ≤ ∑ r ∈ S, 1 / (Nat.totient r : ℝ) := by
    apply Finset.sum_le_sum
    intro r hr
    have hrpos : 0 < r := (Finset.mem_filter.mp hr).2.1
    have hphi : 0 < Nat.totient r := Nat.totient_pos.mpr hrpos
    have hphi_le : Nat.totient r ≤ r := Nat.totient_le r
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hrpos
    have hphiR : 0 < (Nat.totient r : ℝ) := by exact_mod_cast hphi
    have hphi_leR : (Nat.totient r : ℝ) ≤ (r : ℝ) := by exact_mod_cast hphi_le
    exact (div_le_div_iff₀ hrR hphiR).2 (by simpa only [one_mul] using hphi_leR)
  have hfac : 0 < (Q : ℝ) / (Nat.totient Q : ℝ) := by
    exact div_pos (by exact_mod_cast hQ) (by exact_mod_cast Nat.totient_pos.mpr hQ)
  have hmul := mul_le_mul_of_nonneg_left (le_trans hbase hsum) hfac.le
  have hQposR : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hphiQposR : 0 < (Nat.totient Q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hcancel :
    (Q : ℝ) / (Nat.totient Q : ℝ) *
        ((Nat.totient Q : ℝ) / (Q : ℝ) * (Real.log ((z + 1 : ℕ) : ℝ) / 2)) =
      Real.log ((z + 1 : ℕ) : ℝ) / 2 := by
    field_simp [ne_of_gt hQposR, ne_of_gt hphiQposR]
  calc
    Real.log ((z + 1 : ℕ) : ℝ) / 2 =
        (Q : ℝ) / (Nat.totient Q : ℝ) *
          ((Nat.totient Q : ℝ) / (Q : ℝ) * (Real.log ((z + 1 : ℕ) : ℝ) / 2)) :=
      hcancel.symm
    _ ≤ (Q : ℝ) / (Nat.totient Q : ℝ) * ∑ r ∈ S, 1 / (Nat.totient r : ℝ) := hmul
    _ = _ := by rfl

theorem log_ratio_le_squarefree_coprime_inv_totient (Z Q : ℕ) (hQ : 0 < Q) (hQZ : Q ≤ Z) :
    Real.log ((Z : ℝ) / (Q : ℝ)) / 2 ≤
      (Q : ℝ) / (Nat.totient Q : ℝ) *
        ∑
          r ∈
            (Finset.range (Z / Q + 1)).filter (fun r : ℕ => 0 < r ∧ Squarefree r ∧ Nat.Coprime r Q),
          1 / (Nat.totient r : ℝ) := by
  have hz : 1 ≤ Z / Q := (Nat.one_le_div_iff hQ).2 hQZ
  have hbase := log_le_squarefree_coprime_inv_totient_sum (Z / Q) Q hQ hz
  have hQposR : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hZposR : 0 < (Z : ℝ) := by exact_mod_cast (lt_of_lt_of_le hQ hQZ)
  have hdivNat : Z < (Z / Q + 1) * Q := by
    exact (Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self (Z / Q))
  have hdivR : (Z : ℝ) < ((Z / Q + 1 : ℕ) : ℝ) * (Q : ℝ) := by exact_mod_cast hdivNat
  have hratio : (Z : ℝ) / (Q : ℝ) < ((Z / Q + 1 : ℕ) : ℝ) := (div_lt_iff₀ hQposR).2 hdivR
  have hlog : Real.log ((Z : ℝ) / (Q : ℝ)) ≤ Real.log ((Z / Q + 1 : ℕ) : ℝ) :=
    Real.log_le_log (div_pos hZposR hQposR) hratio.le
  have hhalf : Real.log ((Z : ℝ) / (Q : ℝ)) / 2 ≤ Real.log ((Z / Q + 1 : ℕ) : ℝ) / 2 :=
    div_le_div_of_nonneg_right hlog (by norm_num only)
  exact le_trans hhalf hbase

/-- The harmonic sum over the positive integers at most `z` coprime to
`Q`. This is the intermediate sum in the squarefree totient comparison. -/
noncomputable def coprimeHarmonic (z Q : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.Coprime Q), (n : ℝ)⁻¹

/-- Adding a prime coprime to `Q` removes exactly the multiples obtained
by multiplying the shorter coprime interval by that prime. -/
theorem coprimeHarmonic_mul_prime {z Q p : ℕ} (hp : p.Prime) (hpQ : p.Coprime Q) :
    coprimeHarmonic z (Q * p) + (p : ℝ)⁻¹ * coprimeHarmonic (z / p) Q = coprimeHarmonic z Q := by
  let S := (Finset.Icc 1 z).filter (fun n => n.Coprime Q)
  let A := (Finset.Icc 1 (z / p)).filter (fun n => n.Coprime Q)
  have hkeep :
    S.filter (fun n => ¬p ∣ n) = (Finset.Icc 1 z).filter (fun n => n.Coprime (Q * p)) := by
    ext n
    have hc : n.Coprime p ↔ ¬p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    simp only [S, Finset.mem_filter, Nat.coprime_mul_iff_right, hc, and_assoc]
  have hlost : S.filter (fun n => p ∣ n) = A.image (fun n => p * n) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hnS, hnD⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnI, hnQ⟩ := Finset.mem_filter.mp hnS
      obtain ⟨k, heq⟩ := hnD
      subst n
      obtain ⟨hn₁, hnz⟩ := Finset.mem_Icc.mp hnI
      have hk : 1 ≤ k :=
        Nat.one_le_iff_ne_zero.mpr
          (fun he => by
            rw [he, Nat.mul_zero] at hn₁
            exact (by decide : ¬1 ≤ 0) hn₁)
      exact
        Finset.mem_image.mpr
          ⟨k,
            Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr
                  ⟨hk, (Nat.le_div_iff_mul_le hp.pos).mpr ((Nat.mul_comm k p).le.trans hnz)⟩,
                (Nat.coprime_mul_iff_left.mp hnQ).2⟩,
            rfl⟩
    · intro hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hkI, hkQ⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk₁, hkz⟩ := Finset.mem_Icc.mp hkI
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr
                  ⟨Nat.mul_pos hp.pos hk₁,
                    (Nat.mul_comm p k).le.trans ((Nat.le_div_iff_mul_le hp.pos).mp hkz)⟩,
                Nat.coprime_mul_iff_left.mpr ⟨hpQ, hkQ⟩⟩,
            dvd_mul_right p k⟩
  have hsum := Finset.sum_filter_add_sum_filter_not S (fun n => p ∣ n) (fun n => (n : ℝ)⁻¹)
  rw [hkeep, hlost, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)] at hsum
  simp only [Nat.cast_mul, mul_inv, ← Finset.mul_sum] at hsum
  rw [add_comm] at hsum
  exact hsum

/-- The one-prime exclusion costs at most the Euler factor `1 - 1/p`,
since the removed harmonic sum has a shorter cutoff. -/
theorem coprimeHarmonic_mul_prime_lower {z Q p : ℕ} (hp : p.Prime) (hpQ : p.Coprime Q) :
    (1 - (p : ℝ)⁻¹) * coprimeHarmonic z Q ≤ coprimeHarmonic z (Q * p) := by
  have hshort : coprimeHarmonic (z / p) Q ≤ coprimeHarmonic z Q := by
    unfold coprimeHarmonic
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨hnI, hnQ⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn₁, hnz⟩ := Finset.mem_Icc.mp hnI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn₁, hnz.trans (Nat.div_le_self _ _)⟩, hnQ⟩
    · intro n _ _
      exact inv_nonneg.mpr (Nat.cast_nonneg n)
  rw [sub_mul, one_mul]
  have h := mul_le_mul_of_nonneg_left hshort (inv_nonneg.mpr (Nat.cast_nonneg p))
  linarith only [coprimeHarmonic_mul_prime (z := z) hp hpQ, h]

/-- Iterating the one-prime exclusion gives the product of `1 - 1/p`
over the distinct prime factors. Positive prime powers impose the same
coprimality restriction as their underlying primes. -/
private theorem primeFactors_mul_harmonic_le (z Q : ℕ) (hQ : Q ≠ 0) :
    (∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)) * coprimeHarmonic z 1 ≤ coprimeHarmonic z Q := by
  induction Q using Nat.recOnPrimePow with
  | zero => exact (hQ rfl).elim
  | one => rw [Nat.primeFactors_one, Finset.prod_empty, one_mul]
  | prime_pow_mul R p k hp hpR hk
    ih =>
    have hR : R ≠ 0 := fun h => hQ (by rw [h, Nat.mul_zero])
    have hpNot : p ∉ R.primeFactors := fun h => hpR (Nat.dvd_of_mem_primeFactors h)
    have hset : (p ^ k * R).primeFactors = insert p R.primeFactors := by
      rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hR, Nat.primeFactors_prime_pow hk.ne' hp,
        Finset.singleton_union]
    have hsum : coprimeHarmonic z (p ^ k * R) = coprimeHarmonic z (R * p) := by
      simp only [coprimeHarmonic, Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff hk, and_comm]
    have hnonneg : 0 ≤ 1 - (p : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le))
    rw [hset, Finset.prod_insert hpNot, mul_assoc, hsum]
    exact
      (mul_le_mul_of_nonneg_left (ih hR) hnonneg).trans
        (coprimeHarmonic_mul_prime_lower hp (hp.coprime_iff_not_dvd.mpr hpR))

/-- The harmonic sum restricted to terms coprime to a positive modulus
retains at least the fraction `φ(Q)/Q` of the full harmonic sum. -/
theorem totient_mul_harmonic_le_coprime (z Q : ℕ) (hQ : 0 < Q) :
    ((Q.totient : ℝ) / Q) * (harmonic z : ℝ) ≤ coprimeHarmonic z Q := by
  have hphi := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors Q)
  simp only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
    Rat.cast_natCast] at hphi
  have hcast : (Q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hQ).ne'
  have hratio : (Q.totient : ℝ) / Q = ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [hphi, mul_comm, mul_div_assoc, div_self hcast, mul_one]
  have hbase : coprimeHarmonic z 1 = (harmonic z : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    have hf : (Finset.Icc 1 z).filter (fun n => n.Coprime 1) = Finset.Icc 1 z :=
      Finset.filter_eq_self.mpr (fun n _ => Nat.coprime_one_right n)
    simp only [coprimeHarmonic, hf, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [hratio, ← hbase]
  exact primeFactors_mul_harmonic_le z Q hQ.ne'

/-- Finite positive powers of a prime contribute at most `1/(p-1)` to
the reciprocal sum. This is the local factor for a prescribed prime support. -/
private theorem reciprocal_prime_power_sum_le {p : ℕ} (hp : p.Prime) (z : ℕ) :
    (∑ e : Fin (z + 1), ((p : ℝ)⁻¹) ^ (e.val + 1)) ≤ ((p : ℝ) - 1)⁻¹ := by
  let r := (p : ℝ)⁻¹
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp₀ := zero_lt_one.trans hp₁
  have hr : 0 ≤ r := inv_nonneg.mpr hp₀.le
  have hden : 0 < 1 - r := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp₁)
  rw [Fin.sum_univ_eq_sum_range (fun e : ℕ => r ^ (e + 1))]
  change (∑ e ∈ Finset.range (z + 1), r ^ (e + 1)) ≤ _
  simp only [pow_succ, ← Finset.sum_mul]
  apply le_of_mul_le_mul_right _ hden
  have he : ((p : ℝ) - 1)⁻¹ * (1 - r) = r := by
    dsimp only [r]
    field_simp [hp₀.ne', (sub_pos.mpr hp₁).ne']
  rw [he, mul_right_comm, geom_sum_mul_neg]
  exact mul_le_of_le_one_left hr (sub_le_self _ (pow_nonneg hr _))

/-- Integers up to `z` with a prescribed prime support embed into a finite
box of positive exponents. The resulting reciprocal sum is bounded by
the product of the local geometric bounds, including the empty support. -/
theorem reciprocal_prime_support_le (z : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors = P), (n : ℝ)⁻¹) ≤
      ∏ p ∈ P, ((p : ℝ) - 1)⁻¹ := by
  classical
  let S := (Finset.Icc 1 z).filter (fun n => n.primeFactors = P)
  have hN (n : S) : 0 < n.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp n.property).1).1
  have hF (n : S) : n.val.primeFactors = P := (Finset.mem_filter.mp n.property).2
  have hExp (n : S) (p : P) : 0 < n.val.factorization p.val := by
    apply Nat.pos_of_ne_zero
    apply Finsupp.mem_support_iff.mp
    rw [Nat.support_factorization, hF n]
    exact p.property
  let encode (n : S) (p : P) : Fin (z + 1) :=
    ⟨n.val.factorization p.val - 1, by
      have hd : p.val ^ n.val.factorization p.val ∣ n.val := Nat.ordProj_dvd _ _
      have hle :=
        (Nat.lt_pow_self (hP p.val p.property).one_lt).le.trans
          ((Nat.le_of_dvd (hN n) hd).trans
            (Finset.mem_Icc.mp (Finset.mem_filter.mp n.property).1).2)
      exact (Nat.sub_le _ _).trans_lt (Nat.lt_succ_of_le hle)⟩
  let decode (f : P → Fin (z + 1)) : ℕ := ∏ p : P, p.val ^ ((f p).val + 1)
  have hdecode (n : S) : decode (encode n) = n.val := by
    unfold decode
    rw [← Finset.attach_eq_univ (s := P)]
    change (∏ p ∈ P.attach, p.val ^ (n.val.factorization p.val - 1 + 1)) = n.val
    rw [show
        (∏ p ∈ P.attach, p.val ^ (n.val.factorization p.val - 1 + 1)) =
          ∏ p ∈ P.attach, p.val ^ n.val.factorization p.val
        from
        Finset.prod_congr rfl
          (fun p _ => congrArg (fun k : ℕ => p.val ^ k) (Nat.sub_add_cancel (hExp n p)))]
    calc
      _ = ∏ p ∈ P, p ^ n.val.factorization p :=
        Finset.prod_attach P (fun p => p ^ n.val.factorization p)
      _ = n.val := by
        rw [← hF n]
        exact (Nat.prod_primeFactors_pow_factorization (hN n).ne').symm
  let weight (f : P → Fin (z + 1)) : ℝ := ∏ p : P, ((p.val : ℝ)⁻¹) ^ ((f p).val + 1)
  have hweight (n : S) : weight (encode n) = (n.val : ℝ)⁻¹ := by
    rw [← hdecode n]
    simp only [weight, decode, Nat.cast_prod, Nat.cast_pow, Finset.prod_inv_distrib, inv_pow]
  have hinj : Function.Injective encode := fun n m h =>
    Subtype.ext ((hdecode n).symm.trans ((congrArg decode h).trans (hdecode m)))
  calc
    _ = ∑ n ∈ S.attach, weight (encode n) := by
      rw [← Finset.sum_attach S (fun n => (n : ℝ)⁻¹)]
      exact Finset.sum_congr rfl (fun n _ => (hweight n).symm)
    _ = ∑ f ∈ S.attach.image encode, weight f := (Finset.sum_image hinj.injOn).symm
    _ ≤ ∑ f : P → Fin (z + 1), weight f :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun f _ _ =>
          Finset.prod_nonneg fun p _ => pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p.val)) _)
    _ = ∏ p : P, ∑ e : Fin (z + 1), ((p.val : ℝ)⁻¹) ^ (e.val + 1) := by
      exact (Fintype.prod_sum (fun (p : P) (e : Fin (z + 1)) => ((p.val : ℝ)⁻¹) ^ (e.val + 1))).symm
    _ ≤ _ := by
      rw [← Finset.attach_eq_univ (s := P), ← Finset.prod_attach P]
      exact
        Finset.prod_le_prod₀
          (fun p _ =>
            Finset.sum_nonneg fun e _ => pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p.val)) _)
          (fun p _ => reciprocal_prime_power_sum_le (hP p.val p.property) z)

/-- Group the coprime harmonic sum by radical. Each radical stays in the
original cutoff, and its reciprocal fiber contributes at most the reciprocal
of its totient. -/
theorem coprimeHarmonic_le_inv_totient_sum (z Q : ℕ) :
    coprimeHarmonic z Q ≤
      ∑ d ∈ (Finset.range (z + 1)).filter (fun n => 0 < n ∧ Squarefree n ∧ n.Coprime Q),
        (d.totient : ℝ)⁻¹ := by
  classical
  let S := (Finset.Icc 1 z).filter (fun n => n.Coprime Q)
  let D := (Finset.range (z + 1)).filter (fun n => 0 < n ∧ Squarefree n ∧ n.Coprime Q)
  let rad (n : ℕ) := n.primeFactors.prod id
  have hrad (n : ℕ) : Squarefree (rad n) ∧ (rad n).primeFactors = n.primeFactors :=
    NumberTheory.PrimeProducts.squarefree_prime_product_primeFactors _
      (fun _ h => Nat.prime_of_mem_primeFactors h)
  have hmap : ∀ n ∈ S, rad n ∈ D := by
    intro n hn
    obtain ⟨hnI, hnQ⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn₁, hnz⟩ := Finset.mem_Icc.mp hnI
    have hd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hpos := Nat.zero_lt_one.trans_le hn₁
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hpos hd).trans hnz)),
          Nat.pos_of_dvd_of_pos hd hpos, (hrad n).1, hnQ.coprime_dvd_left hd⟩
  change (∑ n ∈ S, (n : ℝ)⁻¹) ≤ ∑ d ∈ D, (d.totient : ℝ)⁻¹
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_le_sum
  intro d hd
  have hsq : Squarefree d := (Finset.mem_filter.mp hd).2.2.1
  have hf :
    (S.filter (fun n => rad n = d)) ⊆
      (Finset.Icc 1 z).filter (fun n => n.primeFactors = d.primeFactors) := by
    intro n hn
    obtain ⟨hnS, hnrad⟩ := Finset.mem_filter.mp hn
    exact
      Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hnS).1, (hrad n).2.symm.trans (congrArg Nat.primeFactors hnrad)⟩
  have hprod : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have hphi := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors d)
    simp only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
      Rat.cast_natCast] at hphi
    rw [hphi]
    conv_lhs =>
      arg 1
      rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.cast_prod]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp₀ : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos).ne'
    rw [mul_sub, mul_one, mul_inv_cancel₀ hp₀]
  calc
    _ ≤ ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors = d.primeFactors), (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hf (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ ∏ p ∈ d.primeFactors, ((p : ℝ) - 1)⁻¹ :=
      reciprocal_prime_support_le z _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    _ = _ := by rw [hprod, Finset.prod_inv_distrib]

end PseudoPrime.AnalyticNumberTheory.Arithmetic
