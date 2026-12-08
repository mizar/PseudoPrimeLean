/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveMoments
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # Maynard's finite sieve coefficient transform -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Maynard's local denominator at `n`. At each prime of `n`, `ω p`
counts the distinct forbidden residues of the affine forms. -/
@[expose] public def sieveLocalDenom (ω : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p - ω p)

/-- The denominator is positive when none of its local factors vanish. -/
public theorem sieve_local_denom_pos (ω : ℕ → ℕ) {n : ℕ}
    (hω : ∀ p ∈ n.primeFactors, ω p < p) : 0 < sieveLocalDenom ω n := by
  exact Finset.prod_pos fun p hp ↦ Nat.sub_pos_of_lt (hω p hp)

/-- The local denominator factors over coprime arguments. This separates
the contribution of a fixed divisor from that of the remaining primes. -/
public theorem sieve_local_denom_mul (ω : ℕ → ℕ) {m n : ℕ} (h : m.Coprime n) :
    sieveLocalDenom ω (m * n) = sieveLocalDenom ω m * sieveLocalDenom ω n := by
  rw [sieveLocalDenom, h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
  rfl

/-- Evaluate the mixed terms of a divisor sieve using the input `y` in
Maynard's coefficient transform. The outer factor is the Möbius sign of
the divisor product times that product. Only componentwise multiples in
`S` are used, and their contributions are divided by the local denominator. -/
@[expose] public noncomputable def maynardTupleCoeff {ι : Type*} [Fintype ι]
    (S : Finset (ι → ℕ)) (ω : ℕ → ℕ) (y : (ι → ℕ) → ℝ) (d : ι → ℕ) : ℝ :=
  ((ArithmeticFunction.moebius (∏ i, d i) : ℤ) : ℝ) * (∏ i, d i : ℕ) *
    ∑ r ∈ S with ∀ i, d i ∣ r i, y r / sieveLocalDenom ω (∏ i, r i)

/-- The coefficient is zero if no input tuple is a componentwise multiple.
This transfers the support conditions of the finite input to the coefficients. -/
public theorem maynard_tuple_coeff_eq_zero {ι : Type*} [Fintype ι]
    (S : Finset (ι → ℕ)) (ω : ℕ → ℕ) (y : (ι → ℕ) → ℝ) (d : ι → ℕ)
    (h : ∀ r ∈ S, ¬ ∀ i, d i ∣ r i) :
    maynardTupleCoeff S ω y d = 0 := by
  classical
  have hempty := Finset.eq_empty_iff_forall_notMem.mpr
    (fun r hr ↦ (h r (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2)
  rw [maynardTupleCoeff, hempty, Finset.sum_empty, mul_zero]

/-- Squarefreeness of the product, the cutoff, the choice of root and
avoidance of the initial modulus and slopes pass to componentwise divisors.
These are the support requirements of the parameter and prime-hit moments. -/
private theorem maynard_support_of_dvd {ι : Type*} [Fintype ι] {L : ι → ℕ → ℕ}
    {A r d : ι → ℕ} {W R : ℕ} (hr : Squarefree (∏ i, r i)) (hcut : (∏ i, r i) ≤ R)
    (hroot : UsesSieveRoots Finset.univ L r) (hW : ∀ i, W.Coprime (r i))
    (hA : ∀ i, (r i).Coprime (A i)) (h : ∀ i, d i ∣ r i) :
    Squarefree (∏ i, d i) ∧ (∏ i, d i) ≤ R ∧ UsesSieveRoots Finset.univ L d ∧
      (∀ i, W.Coprime (d i)) ∧ (∀ i, (d i).Coprime (A i)) := by
  have hd : (∏ i, d i) ∣ ∏ i, r i := Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ h i
  exact ⟨hr.squarefree_of_dvd hd, (Nat.le_of_dvd (Nat.pos_of_ne_zero hr.ne_zero) hd).trans hcut,
    fun i hi p pp hp ↦ hroot i hi p pp (hp.trans (h i)),
    fun i ↦ (hW i).of_dvd_right (h i), fun i ↦ (hA i).of_dvd_left (h i)⟩

/-- The product of `1 + k/p` over the primes of a squarefree integer
is a reciprocal divisor sum, so it costs at most a fixed logarithmic power. -/
private theorem sieve_prime_prod_le {n R : ℕ} (hn : Squarefree n) (hnR : n ≤ R) (k : ℕ) :
    (∏ p ∈ n.primeFactors, (1 + (k : ℝ) / p)) ≤ (1 + Real.log R) ^ k := by
  classical
  let f : Finset ℕ → ℕ := fun s ↦ s.prod id
  have factors (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) : (f s).primeFactors = s :=
    Nat.primeFactors_prod fun p hp ↦ (Nat.mem_primeFactors.mp
      (Finset.mem_powerset.mp hs hp)).1
  have hinj : Set.InjOn f (↑n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro s hs t ht hst
    rw [← factors s hs, ← factors t ht, hst]
  have hmem (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) : f s ∈ Finset.Icc 1 R := by
    have hpos : 0 < f s := Finset.prod_pos fun p hp ↦
      (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hs hp)).1.pos
    have hd : f s ∣ n := (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hs)).trans
      (by change (∏ p ∈ n.primeFactors, p) ∣ n; rw [Nat.prod_primeFactors_of_squarefree hn])
    exact Finset.mem_Icc.mpr ⟨hpos, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn.ne_zero) hd).trans hnR⟩
  have hN := (Nat.pos_of_ne_zero hn.ne_zero).trans_le hnR
  rw [Finset.prod_congr rfl (fun (p : ℕ) _ ↦ add_comm (1 : ℝ) ((k : ℝ) / (p : ℝ))),
    Finset.prod_add_one]
  calc
    _ = ∑ s ∈ n.primeFactors.powerset, (k : ℝ) ^ (f s).primeFactors.card / f s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.prod_div_distrib, Finset.prod_const, factors s hs]
      simp only [f, Nat.cast_prod, id_eq]
    _ ≤ ∑ q ∈ Finset.Icc 1 R, (k : ℝ) ^ q.primeFactors.card / q := by
      rw [← Finset.sum_image (f := fun q : ℕ ↦ (k : ℝ) ^ q.primeFactors.card / q) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmem) fun q _ _ ↦
          div_nonneg (pow_nonneg (Nat.cast_nonneg k) _) (Nat.cast_nonneg q)
    _ ≤ _ := Arithmetic.prime_factor_weight_recip_sum_le hN (fun _ h ↦ h) k

/-- For primes above twice the maximal root count, the reciprocal local
denominator costs at most one fixed power of `1 + log R` divided by `n`.
This bound is uniform in the affine forms and in their actual root counts. -/
public theorem sieve_local_denom_recip_le (ω : ℕ → ℕ) {n R k : ℕ}
    (hn : Squarefree n) (hR : n ≤ R)
    (hk : ∀ p ∈ n.primeFactors, ω p ≤ k ∧ 2 * k < p) :
    (1 : ℝ) / sieveLocalDenom ω n ≤ (1 + Real.log R) ^ (2 * k) / n := by
  have hl (p : ℕ) (hp : p ∈ n.primeFactors) :
      (p : ℝ) / (p - ω p : ℕ) ≤ 1 + ((2 * k : ℕ) : ℝ) / p := by
    obtain ⟨ho, hb⟩ := hk p hp
    have hw : ω p < p := ho.trans_lt ((Nat.le_mul_of_pos_left k (by decide : 0 < 2)).trans_lt hb)
    have hq : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
    have hω : (ω p : ℝ) ≤ k := Nat.cast_le.mpr ho
    have h2 : (2 * k : ℝ) ≤ p := by exact_mod_cast hb.le
    have hdiff : (0 : ℝ) < (p : ℝ) - ω p := sub_pos.mpr (Nat.cast_lt.mpr hw)
    have hhalf : (p : ℝ) ≤ 2 * ((p : ℝ) - ω p) := by linarith only [h2, hω]
    have hv : (ω p : ℝ) / ((p : ℝ) - ω p) ≤ (2 * k : ℝ) / p :=
      (div_le_div_iff₀ hdiff hq).mpr (by
        simpa only [mul_left_comm (k : ℝ), mul_assoc] using
          mul_le_mul hω hhalf hq.le (Nat.cast_nonneg k))
    rw [Nat.cast_sub hw.le, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = (((p : ℝ) - ω p) + ω p) / ((p : ℝ) - ω p) := by rw [sub_add_cancel]
      _ = 1 + (ω p : ℝ) / ((p : ℝ) - ω p) := by rw [add_div, div_self hdiff.ne']
      _ ≤ _ := add_le_add (le_refl 1) hv
  have hd := sieve_local_denom_pos ω (fun p hp ↦
    (hk p hp).1.trans_lt ((Nat.le_mul_of_pos_left k (by decide : 0 < 2)).trans_lt (hk p hp).2))
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn.ne_zero)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hd) hnR, one_mul, ←
    div_le_iff₀ (Nat.cast_pos.mpr hd)]
  calc
    _ = ∏ p ∈ n.primeFactors, (p : ℝ) / (p - ω p : ℕ) := by
      rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hn, sieveLocalDenom]
    _ ≤ ∏ p ∈ n.primeFactors, (1 + ((2 * k : ℕ) : ℝ) / p) :=
      Finset.prod_le_prod₀ (fun p _ ↦ div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg _)) hl
    _ ≤ _ := sieve_prime_prod_le hn hR (2 * k)

/-- For fixed `d`, the map taking a multiple tuple to its coordinatewise
quotient is injective. Extending to the whole box gives one harmonic factor
per coordinate, uniformly in the initial tuple. -/
private theorem tuple_quotient_harmonic_le {ι : Type*} [Fintype ι]
    {S : Finset (ι → ℕ)} {d : ι → ℕ} {R : ℕ} (hR : 1 ≤ R)
    (hd : ∀ r ∈ S, ∀ i, d i ∣ r i)
    (hr : ∀ r ∈ S, ∀ i, r i ∈ Finset.Icc 1 R) :
    (∑ r ∈ S, ∏ i, (1 : ℝ) / (r i / d i : ℕ)) ≤
      (1 + Real.log R) ^ Fintype.card ι := by
  classical
  let f (r : ι → ℕ) (i : ι) := r i / d i
  have hinj : Set.InjOn f (↑S : Set (ι → ℕ)) := by
    intro r hr' s hs' h
    funext i
    have hi := congrFun h i
    change r i / d i = s i / d i at hi
    rw [← Nat.div_mul_cancel (hd r hr' i), hi, Nat.div_mul_cancel (hd s hs' i)]
  have hf : S.image f ⊆ Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 R) := by
    refine Finset.image_subset_iff.mpr fun r hr' ↦ Fintype.mem_piFinset.mpr fun i ↦ ?_
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp (hr r hr' i)
    have hq : r i / d i ≠ 0 := by
      intro hz
      apply (Nat.ne_of_gt hpos)
      rw [← Nat.div_mul_cancel (hd r hr' i), hz, zero_mul]
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hq, (Nat.div_le_self _ _).trans hle⟩
  rw [← Finset.sum_image (f := fun q : ι → ℕ ↦ ∏ i, (1 : ℝ) / q i) hinj]
  calc
    _ ≤ ∑ q ∈ Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 R), ∏ i, (1 : ℝ) / q i :=
      Finset.sum_le_sum_of_subset_of_nonneg hf fun q _ _ ↦
        Finset.prod_nonneg fun i _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg (q i))
    _ = (∑ q ∈ Finset.Icc 1 R, (1 : ℝ) / q) ^ Fintype.card ι := by
      rw [Finset.sum_prod_piFinset (Finset.Icc 1 R) (fun (_ : ι) (q : ℕ) ↦ (1 : ℝ) / q),
        Finset.prod_const, Finset.card_univ]
    _ ≤ _ := by
      apply pow_le_pow_left₀
        (Finset.sum_nonneg fun q _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg q))
      simpa only [Nat.cast_one, one_pow, pow_one] using
        Arithmetic.prime_factor_weight_recip_sum_le hR (fun _ h ↦ h) 1

/-- A componentwise divisor contributes its fixed product divided by the
product of the multiple tuple. The ratio separates into reciprocal quotients. -/
private theorem tuple_prod_div_eq {ι : Type*} [Fintype ι] {r d : ι → ℕ}
    (hd : ∀ i, d i ∣ r i) (hr : ∀ i, 0 < r i) :
    ((∏ i, d i : ℕ) : ℝ) / (∏ i, r i : ℕ) = ∏ i, (1 : ℝ) / (r i / d i : ℕ) := by
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdi : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos (hd i) (hr i))
  have hi : ((r i / d i : ℕ) : ℝ) * (d i : ℝ) = (r i : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (hd i)
  calc
    _ = (1 * (d i : ℝ)) / (((r i / d i : ℕ) : ℝ) * (d i : ℝ)) := by rw [hi, one_mul]
    _ = _ := mul_div_mul_right _ _ hdi.ne'

/-- Bounded input profiles give logarithmically bounded sieve coefficients.
Each local denominator costs `(1 + log R)^(2*k)`, and summing over the
coordinatewise quotients costs at most one further logarithm per coordinate.
Here `k` bounds the root count and every prime in the support exceeds `2*k`. -/
public theorem maynard_tuple_coeff_le {ι : Type*} [Fintype ι]
    (S : Finset (ι → ℕ)) (ω : ℕ → ℕ) (y : (ι → ℕ) → ℝ) (d : ι → ℕ)
    {R k : ℕ} {M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hy : ∀ r ∈ S, |y r| ≤ M)
    (hs : ∀ r ∈ S, Squarefree (∏ i, r i) ∧ (∏ i, r i) ≤ R)
    (hω : ∀ r ∈ S, ∀ p ∈ (∏ i, r i).primeFactors, ω p ≤ k ∧ 2 * k < p) :
    |maynardTupleCoeff S ω y d| ≤ M * (1 + Real.log R) ^ (2 * k + Fintype.card ι) := by
  classical
  let U := S.filter fun r ↦ ∀ i, d i ∣ r i
  let Z := (1 + Real.log R) ^ (2 * k)
  have hZ : 0 ≤ Z := pow_nonneg (add_nonneg zero_le_one
    (Real.log_nonneg (Nat.one_le_cast.mpr hR))) _
  have hU (r : ι → ℕ) (hr : r ∈ U) := (Finset.mem_filter.mp hr)
  have hrpos (r : ι → ℕ) (hr : r ∈ S) (i : ι) : 0 < r i :=
    Nat.pos_of_dvd_of_pos (Finset.dvd_prod_of_mem r (Finset.mem_univ i))
      (Nat.pos_of_ne_zero (hs r hr).1.ne_zero)
  have hrbox (r : ι → ℕ) (hr : r ∈ S) (i : ι) : r i ∈ Finset.Icc 1 R :=
    Finset.mem_Icc.mpr ⟨hrpos r hr i, (Nat.le_of_dvd (Nat.pos_of_ne_zero (hs r hr).1.ne_zero)
      (Finset.dvd_prod_of_mem r (Finset.mem_univ i))).trans (hs r hr).2⟩
  have hμ' (n : ℕ) : |ArithmeticFunction.moebius n| ≤ 1 := by
    by_cases hn : Squarefree n
    · exact (ArithmeticFunction.abs_moebius_eq_one_of_squarefree hn).le
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn, abs_zero]
      exact zero_le_one
  have hμ (n : ℕ) : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast hμ' n
  have hp (r : ι → ℕ) (hr : r ∈ U) :
      ((∏ i, d i : ℕ) : ℝ) * |y r / sieveLocalDenom ω (∏ i, r i)| ≤
        (M * Z) * ∏ i, (1 : ℝ) / (r i / d i : ℕ) := by
    obtain ⟨hrS, hrd⟩ := hU r hr
    have hden := sieve_local_denom_recip_le ω (hs r hrS).1 (hs r hrS).2 (hω r hrS)
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (sieveLocalDenom ω (∏ i, r i))),
      div_eq_mul_one_div]
    calc
      _ ≤ ((∏ i, d i : ℕ) : ℝ) * (M * (Z / (∏ i, r i : ℕ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hy r hrS) hden
          (div_nonneg zero_le_one (Nat.cast_nonneg _)) hM) (Nat.cast_nonneg _)
      _ = (M * Z) * (((∏ i, d i : ℕ) : ℝ) / (∏ i, r i : ℕ)) := by
        simp only [div_eq_mul_inv]
        ac_rfl
      _ = _ := by rw [tuple_prod_div_eq hrd (hrpos r hrS)]
  unfold maynardTupleCoeff
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (∏ i, d i))]
  change |((ArithmeticFunction.moebius (∏ i, d i) : ℤ) : ℝ)| * ((∏ i, d i : ℕ) : ℝ) *
    |∑ r ∈ U, y r / sieveLocalDenom ω (∏ i, r i)| ≤ _
  calc
    _ ≤ ((∏ i, d i : ℕ) : ℝ) * ∑ r ∈ U, |y r / sieveLocalDenom ω (∏ i, r i)| := by
      exact mul_le_mul (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hμ _) (Nat.cast_nonneg (∏ i, d i)))
        (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (Nat.cast_nonneg _)
    _ ≤ (M * Z) * ∑ r ∈ U, ∏ i, (1 : ℝ) / (r i / d i : ℕ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum hp
    _ ≤ _ := by
      rw [pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (tuple_quotient_harmonic_le hR (fun r hr ↦ (hU r hr).2)
          (fun r hr ↦ hrbox r (hU r hr).1)) (mul_nonneg hM hZ)

/-- The finite support used to form a Selberg square: componentwise
divisors of the input tuples, with each coordinate in the cutoff box. -/
@[expose] public noncomputable def maynardDivisorTuples {ι : Type*} [Fintype ι]
    (S : Finset (ι → ℕ)) (R : ℕ) : Finset (ι → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : ι ↦ Finset.Icc 1 R).filter fun d ↦ ∃ r ∈ S, ∀ i, d i ∣ r i

/-- The support contains every componentwise divisor when the input products
are positive and within the cutoff. This gives a witness for downstream
coprimality and squarefree hypotheses without exposing a list of tuples. -/
public theorem mem_maynard_divisor_tuples {ι : Type*} [Fintype ι]
    {S : Finset (ι → ℕ)} {R : ℕ} {d : ι → ℕ}
    (hS : ∀ r ∈ S, 0 < ∏ i, r i) (hR : ∀ r ∈ S, (∏ i, r i) ≤ R) :
    d ∈ maynardDivisorTuples S R ↔ ∃ r ∈ S, ∀ i, d i ∣ r i := by
  classical
  rw [maynardDivisorTuples, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun ⟨r, hr, hd⟩ ↦ ⟨fun i ↦ ?_, r, hr, hd⟩⟩
  have hdi : d i ∣ ∏ j, r j := (hd i).trans (Finset.dvd_prod_of_mem r (Finset.mem_univ i))
  exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdi (hS r hr),
    (Nat.le_of_dvd (hS r hr) hdi).trans (hR r hr)⟩

/-- Every tuple used to form the weight satisfies the support conditions for
the integer, prime-hit and small-factor moments. In particular, each entry
is squarefree and coprime to the corresponding slope. -/
public theorem maynard_divisor_tuple_spec {ι : Type*} [Fintype ι]
    {S : Finset (ι → ℕ)} {L : ι → ℕ → ℕ} {A d : ι → ℕ} {W R : ℕ}
    (hS : ∀ r ∈ S, Squarefree (∏ i, r i) ∧ (∏ i, r i) ≤ R)
    (hL : ∀ r ∈ S, UsesSieveRoots Finset.univ L r)
    (hW : ∀ r ∈ S, ∀ i, W.Coprime (r i)) (hA : ∀ r ∈ S, ∀ i, (r i).Coprime (A i))
    (hd : d ∈ maynardDivisorTuples S R) :
    (∏ i, d i) ≤ R ∧ UsesSieveRoots Finset.univ L d ∧
      ∀ i, Squarefree (d i) ∧ W.Coprime (d i) ∧ (d i).Coprime (A i) := by
  obtain ⟨r, hr, hrd⟩ := (mem_maynard_divisor_tuples
    (fun s hs ↦ Nat.pos_of_ne_zero (hS s hs).1.ne_zero) (fun s hs ↦ (hS s hs).2)).mp hd
  obtain ⟨hsq, hcut, hroot, hw, ha⟩ :=
    maynard_support_of_dvd (hS r hr).1 (hS r hr).2 (hL r hr) (hW r hr) (hA r hr) hrd
  exact ⟨hcut, hroot, fun i ↦
    ⟨hsq.squarefree_of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ i)), hw i, ha i⟩⟩

/-- Evaluating the coefficient outside the corresponding finite support gives zero.
Thus the Selberg weight can sum over that support with its full cutoff. -/
public theorem maynard_tuple_coeff_off_support {ι : Type*} [Fintype ι]
    {S : Finset (ι → ℕ)} {R : ℕ} (ω : ℕ → ℕ) (y : (ι → ℕ) → ℝ) {d : ι → ℕ}
    (hS : ∀ r ∈ S, Squarefree (∏ i, r i) ∧ (∏ i, r i) ≤ R)
    (hd : d ∉ maynardDivisorTuples S R) : maynardTupleCoeff S ω y d = 0 := by
  apply maynard_tuple_coeff_eq_zero
  intro r hr h
  exact hd ((mem_maynard_divisor_tuples
    (fun s hs ↦ Nat.pos_of_ne_zero (hS s hs).1.ne_zero) (fun s hs ↦ (hS s hs).2)).mpr
      ⟨r, hr, h⟩)

/-- The uniform coefficient bound in the form used by the sieve moment errors.
For a fixed bound on the input, the extra logarithm absorbs the prefactor
once the logarithm of the dyadic scale crosses the stated threshold. -/
public theorem maynard_tuple_coeff_le_log_pow {ι : Type*} [Fintype ι]
    (S : Finset (ι → ℕ)) (ω : ℕ → ℕ) (y : (ι → ℕ) → ℝ) (d : ι → ℕ)
    {R k : ℕ} {M Y : ℝ} (hR : 1 ≤ R) (hRY : (R : ℝ) ≤ Y) (hM : 0 ≤ M)
    (hy : ∀ r ∈ S, |y r| ≤ M)
    (hs : ∀ r ∈ S, Squarefree (∏ i, r i) ∧ (∏ i, r i) ≤ R)
    (hω : ∀ r ∈ S, ∀ p ∈ (∏ i, r i).primeFactors, ω p ≤ k ∧ 2 * k < p)
    (hY : 1 ≤ Real.log Y) (hC : M * (2 : ℝ) ^ (2 * k + Fintype.card ι) ≤ Real.log Y) :
    |maynardTupleCoeff S ω y d| ≤ (Real.log Y) ^ (2 * k + Fintype.card ι + 1) := by
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hR) hRY
  have hL : 1 + Real.log R ≤ 2 * Real.log Y := by linarith only [hlog, hY]
  refine (maynard_tuple_coeff_le S ω y d hR hM hy hs hω).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hL _) hM).trans ?_
  · exact add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hR))
  · rw [mul_pow, ← mul_assoc, pow_succ, mul_comm (_ ^ _) (Real.log Y)]
    exact mul_le_mul_of_nonneg_right hC (pow_nonneg (zero_le_one.trans hY) _)

/-- Move a linear sum of the sieve coefficients to the profile side of
Maynard's transform. Each profile value then multiplies a sum over its
componentwise divisors, which can be factored over primes in moment proofs. -/
public theorem sum_maynard_tuple_coeff {ι : Type*} [Fintype ι]
    (D S : Finset (ι → ℕ)) (ω : ℕ → ℕ) (y g : (ι → ℕ) → ℝ) :
    (∑ d ∈ D, maynardTupleCoeff S ω y d * g d) =
      ∑ r ∈ S, (y r / sieveLocalDenom ω (∏ i, r i)) *
        ∑ d ∈ D with ∀ i, d i ∣ r i,
          ((ArithmeticFunction.moebius (∏ i, d i) : ℤ) : ℝ) * (∏ i, d i : ℕ) * g d := by
  classical
  simp only [maynardTupleCoeff, Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases h : ∀ i, d i ∣ r i
  · simp only [ite_eq_left h]
    ac_rfl
  · simp only [ite_eq_right h, mul_zero, zero_mul]

end PseudoPrime.AnalyticNumberTheory.AGP
