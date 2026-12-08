/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveIntegral

/-! # Finite Euler corrections for the Selberg diagonal -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Coefficients of the inverse of the geometric harmonic weight at a prime.
Only the exponents zero and one contribute. -/
@[expose]
public def harmonicEulerInv (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -x
  | _ + 2 => 0

/-- The inverse coefficients shifted by one exponent. This term is used
when the squarefree weight assigns the prime to one coordinate. -/
@[expose]
public def harmonicEulerInvShift (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => harmonicEulerInv x n

/-- Convolution of the inverse step with the geometric weight recovers
the indicator of exponent zero. -/
public theorem harmonic_euler_inv_sum (x : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), harmonicEulerInv x j * x ^ (m - j)) = if m = 0 then 1 else 0 := by
  cases m with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, harmonicEulerInv, Nat.sub_zero, pow_zero,
      mul_one, ite_true]
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [harmonicEulerInv, zero_mul, Finset.sum_const_zero, zero_add, Nat.add_sub_cancel,
      Nat.sub_zero, one_mul, Nat.succ_ne_zero, ite_false, pow_succ, neg_mul]
    rw [mul_comm (x ^ m) x, neg_add_cancel]

/-- Convolution of the shifted inverse step recovers the indicator of
exponent one. -/
public theorem harmonic_euler_inv_shift_sum (x : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), harmonicEulerInvShift x j * x ^ (m - j)) =
      if m = 1 then 1 else 0 := by
  cases m with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, harmonicEulerInvShift, zero_mul, Nat.zero_ne_one,
      ite_false]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [harmonicEulerInvShift, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub,
      harmonic_euler_inv_sum, Nat.succ.injEq]

/-- The nonzero exponent patterns of a squarefree product are the zero
tuple and a single exponent one. The coefficient `α i` is the weight
if coordinate `i` receives the prime, and zero if it is ineligible. -/
@[expose]
public noncomputable def squarefreeEulerWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ)
    (v : ι → ℕ) : ℝ :=
  (∏ i, if v i = 0 then 1 else 0) + ∑ i, α i * ∏ j, if v j = (if j = i then 1 else 0) then 1 else 0

/-- Multiply the squarefree local weight by the inverse of the harmonic
weight in each coordinate. The first term corresponds to the prime
being absent, and a shifted inverse contributes for each allowed position. -/
@[expose]
public noncomputable def squarefreeEulerCorrection {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ)
    (α : ι → ℝ) (v : ι → ℕ) : ℝ :=
  (∏ i, harmonicEulerInv x (v i)) +
    ∑ i, α i * ∏ j, (if j = i then harmonicEulerInvShift x (v j) else harmonicEulerInv x (v j))

/-- Convolution of a product of scalar weights with the product harmonic
weight splits into the scalar convolutions. All exponent sums are finite. -/
private theorem harmonic_box_conv_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ)
    (f : ι → ℕ → ℝ) (v : ι → ℕ) :
    (∑ w ∈ Fintype.piFinset (fun i ↦ Finset.range (v i + 1)),
        (∏ i, f i (w i)) * ∏ i, x ^ (v i - w i)) =
      ∏ i, ∑ j ∈ Finset.range (v i + 1), f i j * x ^ (v i - j) := by
  simp only [← Finset.prod_mul_distrib]
  exact
    (Finset.prod_univ_sum (fun i ↦ Finset.range (v i + 1)) (fun i j ↦ f i j * x ^ (v i - j))).symm

/-- The squarefree local weight is exactly the harmonic convolution of
its signed Euler correction. This identity includes exclusion of repeated
or shared prime factors through the correction coefficients. -/
public theorem squarefree_euler_harmonic_conv {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ)
    (α : ι → ℝ) (v : ι → ℕ) :
    (∑ w ∈ Fintype.piFinset (fun i ↦ Finset.range (v i + 1)),
        squarefreeEulerCorrection x α w * ∏ i, x ^ (v i - w i)) =
      squarefreeEulerWeight α v := by
  let D := Fintype.piFinset (fun i ↦ Finset.range (v i + 1))
  let G (w : ι → ℕ) := ∏ i, x ^ (v i - w i)
  let H (j : ι) (n : ℕ) := harmonicEulerInv x n
  let H' (i j : ι) (n : ℕ) := if j = i then harmonicEulerInvShift x n else H j n
  have hprod : (∑ w ∈ D, (∏ j, H j (w j)) * G w) = ∏ j, if v j = 0 then 1 else 0 := by
    rw [harmonic_box_conv_prod x H v]
    exact Finset.prod_congr rfl fun j _ ↦ harmonic_euler_inv_sum x (v j)
  have hshift (i : ι) :
    (∑ w ∈ D, (∏ j, H' i j (w j)) * G w) =
      ∏ j, if v j = (if j = i then 1 else 0) then 1 else 0 := by
    rw [harmonic_box_conv_prod x (H' i) v]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases h : j = i
    · simpa only [H', ite_eq_left h] using harmonic_euler_inv_shift_sum x (v j)
    · simpa only [H', H, ite_eq_right h] using harmonic_euler_inv_sum x (v j)
  calc
    _ = (∑ w ∈ D, (∏ j, H j (w j)) * G w) + ∑ i, α i * ∑ w ∈ D, (∏ j, H' i j (w j)) * G w := by
      simp only [squarefreeEulerCorrection, D, G, H, H', add_mul, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm (s := D)]
    _ = _ := by simp only [hprod, hshift, squarefreeEulerWeight]

/-- The correction is supported on exponent vectors with each entry at
most two. This includes the repeated-prime terms needed for cancellation. -/
public theorem squarefree_euler_correction_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ)
    (α : ι → ℝ) (v : ι → ℕ) {i : ι} (hi : 2 < v i) : squarefreeEulerCorrection x α v = 0 := by
  have h₁ : harmonicEulerInv x (v i) = 0 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ v i from hi.le)
    rw [hn, Nat.add_comm 2 n, harmonicEulerInv]
  have h₂ : harmonicEulerInvShift x (v i) = 0 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 3 ≤ v i from hi)
    rw [hn, Nat.add_comm 3 n]
    rfl
  rw [squarefreeEulerCorrection, Finset.prod_eq_zero (Finset.mem_univ i) h₁, zero_add]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ i) ?_, mul_zero]
  by_cases h : i = j
  · rw [ite_eq_left h, h₂]
  · rw [ite_eq_right h, h₁]

/-- The constant coefficient of the Euler correction is one. -/
public theorem squarefree_euler_correction_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ)
    (α : ι → ℝ) : squarefreeEulerCorrection x α (fun _ ↦ 0) = 1 := by
  rw [squarefreeEulerCorrection]
  simp only [harmonicEulerInv, harmonicEulerInvShift, Finset.prod_const_one]
  have h : (∑ i, α i * ∏ j, if j = i then (0 : ℝ) else 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.prod_eq_zero (f := fun j ↦ if j = i then (0 : ℝ) else 1) (Finset.mem_univ i)
        (ite_eq_left rfl),
      mul_zero]
  rw [h, add_zero]

/-- At a single exponent one the correction is the difference between
the local sieve weight and the harmonic weight of the prime. -/
public theorem squarefree_euler_correction_linear {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ)
    (α : ι → ℝ) (i : ι) :
    squarefreeEulerCorrection x α (fun j ↦ if j = i then 1 else 0) = α i - x := by
  have hprod : (∏ j, harmonicEulerInv x (if j = i then 1 else 0)) = -x := by
    refine
      (Finset.prod_eq_single i (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim)).trans ?_
    · rw [ite_eq_right hj, harmonicEulerInv]
    · rw [ite_eq_left rfl, harmonicEulerInv]
  have hsum :
    (∑ l,
        α l *
          ∏ j,
            if j = l then harmonicEulerInvShift x (if j = i then 1 else 0)
            else harmonicEulerInv x (if j = i then 1 else 0)) =
      α i := by
    rw [Finset.sum_eq_single i (fun l _ hl ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim)]
    · have hp :
        (∏ j,
            if j = i then harmonicEulerInvShift x (if j = i then 1 else 0)
            else harmonicEulerInv x (if j = i then 1 else 0)) =
          1 := by
        refine Finset.prod_eq_one fun j _ ↦ ?_
        by_cases h : j = i
        · simp only [ite_eq_left h, harmonicEulerInvShift, harmonicEulerInv]
        · simp only [ite_eq_right h, harmonicEulerInv]
      rw [hp, mul_one]
    · rw [Finset.prod_eq_zero (Finset.mem_univ l) ?_, mul_zero]
      rw [ite_eq_left rfl, ite_eq_right hl, harmonicEulerInvShift]
  rw [squarefreeEulerCorrection, hprod, hsum, add_comm, sub_eq_add_neg]

/-- The sum of all local corrections is the local Euler factor after
removing the harmonic part, namely `(1 + Σ α) (1-x)^k`. -/
public theorem squarefree_euler_correction_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ)
    (α : ι → ℝ) :
    (∑ v ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range 3), squarefreeEulerCorrection x α v) =
      (1 + ∑ i, α i) * (1 - x) ^ Fintype.card ι := by
  let D := Fintype.piFinset (fun _ : ι ↦ Finset.range 3)
  have hbase : (∑ j ∈ Finset.range 3, harmonicEulerInv x j) = 1 - x := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, harmonicEulerInv,
      add_zero, zero_add, sub_eq_add_neg]
  have hshift : (∑ j ∈ Finset.range 3, harmonicEulerInvShift x j) = 1 - x := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, harmonicEulerInvShift,
      harmonicEulerInv, zero_add, sub_eq_add_neg]
  have hb : (∑ v ∈ D, ∏ j, harmonicEulerInv x (v j)) = (1 - x) ^ Fintype.card ι := by
    rw [← Finset.prod_univ_sum (fun _ : ι ↦ Finset.range 3) (fun _ j ↦ harmonicEulerInv x j), hbase,
      Finset.prod_const, Finset.card_univ]
  have hs (i : ι) :
    (∑ v ∈ D, ∏ j, if j = i then harmonicEulerInvShift x (v j) else harmonicEulerInv x (v j)) =
      (1 - x) ^ Fintype.card ι := by
    rw [←
      Finset.prod_univ_sum (fun _ : ι ↦ Finset.range 3)
        (fun j v ↦ if j = i then harmonicEulerInvShift x v else harmonicEulerInv x v),
      ← Finset.card_univ (α := ι), ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases h : j = i
    · simp only [ite_eq_left h, hshift]
    · simp only [ite_eq_right h, hbase]
  simp only [squarefreeEulerCorrection, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := D), add_mul, one_mul, Finset.sum_mul]
  simp only [← Finset.mul_sum, hs]
  exact congrArg (· + _) hb

/-- The basic local weight is supported exactly by the zero vector and
the unit vectors, with the prescribed weights on those vectors. -/
public theorem squarefree_euler_weight_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ)
    (v : ι → ℕ) :
    squarefreeEulerWeight α v =
      (if v = 0 then 1 else 0) + ∑ i, if v = (fun j ↦ if j = i then 1 else 0) then α i else 0 := by
  have h (w : ι → ℕ) : (∏ j, if v j = w j then (1 : ℝ) else 0) = if v = w then 1 else 0 := by
    by_cases hv : v = w
    · simp only [hv, ite_true, Finset.prod_const_one]
    · rw [ite_eq_right hv]
      have h' : ¬∀ j, v j = w j := fun h ↦ hv (funext h)
      obtain ⟨j, hj⟩ := not_forall.mp h'
      exact
        Finset.prod_eq_zero (f := fun j ↦ if v j = w j then (1 : ℝ) else 0) (Finset.mem_univ j)
          (ite_eq_right hj)
  have h0 := h (0 : ι → ℕ)
  simp only [Pi.zero_apply] at h0
  rw [squarefreeEulerWeight, h0]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [h (fun j ↦ if j = i then 1 else 0)]
  split
  · rw [mul_one]
  · rw [mul_zero]

/-- The coefficient for assigning a prime to one coordinate in the
concrete diagonal. Primes dividing the initial modulus, primes below the
cutoff, and ineligible coordinates have zero weight. -/
@[expose]
public noncomputable def maynardEulerAlpha {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W p : ℕ) (i : ι) :
    ℝ := by
  classical
    exact
    if 2 * Fintype.card ι < p ∧ W.Coprime p ∧ i ∈ sievePrimeChoices Finset.univ A B p then
      1 / ((p : ℝ) - affineSieveRootCount Finset.univ A B p)
    else 0

/-- The actual local diagonal coefficients sum to the number of root
residues divided by the local denominator, provided the prime is allowed
by the initial modulus and cutoff. -/
public theorem maynard_euler_alpha_sum {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W : ℕ) {p : ℕ}
    (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i)) (hlarge : 2 * Fintype.card ι < p)
    (hW : W.Coprime p) :
    (∑ i, maynardEulerAlpha A B W p i) =
      (affineSieveRootCount Finset.univ A B p : ℝ) /
        ((p : ℝ) - affineSieveRootCount Finset.univ A B p) := by
  classical
  let J := sievePrimeChoices Finset.univ A B p
  let ω := affineSieveRootCount Finset.univ A B p
  have h (i : ι) : maynardEulerAlpha A B W p i = if i ∈ J then 1 / ((p : ℝ) - ω) else 0 := by
    rw [maynardEulerAlpha]
    by_cases hi : i ∈ J
    · rw [ite_eq_left ⟨hlarge, hW, hi⟩, ite_eq_left hi]
    · rw [ite_eq_right (fun h : _ ∧ _ ∧ _ ↦ hi h.2.2), ite_eq_right hi]
  have hfilter : Finset.univ.filter (fun i ↦ i ∈ J) = J := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  calc
    _ = (J.card : ℝ) / ((p : ℝ) - ω) := by
      simp only [h, ← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ = _ :=
      congrArg (fun n : ℕ ↦ (n : ℝ) / ((p : ℝ) - ω))
        (sieve_prime_choices_card Finset.univ A B hp (fun i _ ↦ hAB i))

/-- The Euler correction has the usual normalized local mass
`(1 + ω(p)/(p-ω(p))) (1-1/p)^k` at an allowed prime. -/
public theorem maynard_euler_correction_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W : ℕ) {p : ℕ} (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i))
    (hlarge : 2 * Fintype.card ι < p) (hW : W.Coprime p) :
    let ω := (affineSieveRootCount Finset.univ A B p : ℝ)
    (∑ v ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range 3),
        squarefreeEulerCorrection (1 / p) (maynardEulerAlpha A B W p) v) =
      (1 + ω / ((p : ℝ) - ω)) * (1 - (1 : ℝ) / p) ^ Fintype.card ι := by
  intro ω
  rw [squarefree_euler_correction_mass, maynard_euler_alpha_sum A B W hp hAB hlarge hW]

/-- At a unit exponent vector the squarefree local weight is the
coefficient of that coordinate. -/
public theorem squarefree_euler_weight_unit {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ)
    (i : ι) : squarefreeEulerWeight α (fun j ↦ if j = i then 1 else 0) = α i := by
  let u (i j : ι) : ℕ := if j = i then 1 else 0
  have h0 : u i ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp only [u, ite_true, Pi.zero_apply, Nat.one_ne_zero] at hi
  have hne (j : ι) (hj : j ≠ i) : u i ≠ u j := by
    intro h
    have hi := congrFun h i
    simp only [u, ite_true, ite_eq_right (Ne.symm hj), Nat.one_ne_zero] at hi
  change squarefreeEulerWeight α (u i) = _
  rw [squarefree_euler_weight_eq, ite_eq_right h0, zero_add]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right (hne j hj))
      (fun h ↦ (h (Finset.mem_univ i)).elim),
    ite_eq_left rfl]

private theorem maynard_input_prime_data {ι : Type*} [Fintype ι] {A B r : ι → ℕ} {W R : ℕ}
    (hr : r ∈ maynardAffineInput A B W R) :
    Squarefree (∏ i, r i) ∧
      (∀ p ∈ (∏ i, r i).primeFactors, 2 * Fintype.card ι < p) ∧ ∀ i, W.Coprime (r i) := by
  classical
  obtain ⟨_, hsq, _, hp, hW⟩ := Finset.mem_filter.mp hr
  exact ⟨hsq, hp, fun i ↦ (hW i).1⟩

/-- At each prime of an admissible squarefree tuple, the local weight
recovers the reciprocal root-count denominator. Exactly one coordinate
contains the prime, and that coordinate is eligible. -/
public theorem maynard_euler_weight_on_input {ι : Type*} [Fintype ι] [DecidableEq ι] {A B r : ι → ℕ}
    {W R p : ℕ} (hr : r ∈ maynardAffineInput A B W R) (hp : p ∈ (∏ i, r i).primeFactors) :
    squarefreeEulerWeight (maynardEulerAlpha A B W p) (fun i ↦ (r i).factorization p) =
      1 / ((p : ℝ) - affineSieveRootCount Finset.univ A B p) := by
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨i, _, hi⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hpd
  obtain ⟨hs, hlarge, hW⟩ := maynard_input_prime_data hr
  have hsq (j : ι) : Squarefree (r j) :=
    hs.squarefree_of_dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ j))
  have him := Nat.mem_primeFactors.mpr ⟨hpp, hi, (hsq i).ne_zero⟩
  have he : (fun j ↦ (r j).factorization p) = fun j ↦ if j = i then 1 else 0 := by
    funext j
    by_cases h : j = i
    · rw [h, ite_eq_left rfl]
      exact Nat.factorization_eq_one_of_squarefree (hsq i) hpp hi
    · rw [ite_eq_right h]
      by_contra hn
      have hj := Nat.mem_primeFactors.mpr ⟨hpp, Nat.dvd_of_factorization_pos hn, (hsq j).ne_zero⟩
      exact
        h
          (Option.some.inj
            ((tuple_prime_coordinate_eq hs hj).symm.trans (tuple_prime_coordinate_eq hs him)))
  rw [he, squarefree_euler_weight_unit, maynardEulerAlpha]
  rw [ite_eq_left ⟨hlarge p hp, (hW i).of_dvd_right hi, maynard_input_prime_choice hr him⟩]

/-- The finite diagonal weight is a product of local squarefree weights
over the primes of the tuple product. In particular the diagonal sum can
use the Euler corrections without changing its normalization. -/
public theorem maynard_diagonal_weight_euler {ι : Type*} [Fintype ι] [DecidableEq ι] {A B r : ι → ℕ}
    {W R : ℕ} (hr : r ∈ maynardAffineInput A B W R) :
    1 / (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ) =
      ∏ p ∈ (∏ i, r i).primeFactors,
        squarefreeEulerWeight (maynardEulerAlpha A B W p) (fun i ↦ (r i).factorization p) := by
  let P := (∏ i, r i).primeFactors
  let ω := affineSieveRootCount Finset.univ A B
  calc
    _ = (∏ _ ∈ P, (1 : ℝ)) / ∏ p ∈ P, ((p - ω p : ℕ) : ℝ) := by
      rw [Finset.prod_const_one, ← Nat.cast_prod]
      rfl
    _ = ∏ p ∈ P, (1 : ℝ) / (p - ω p : ℕ) := by rw [Finset.prod_div_distrib]
    _ = _ := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hω : ω p ≤ p := by
        change affineSieveRootCount Finset.univ A B p ≤ p
        unfold affineSieveRootCount
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range p)
      rw [Nat.cast_sub hω, maynard_euler_weight_on_input hr hp]

/-- A product of the raw squarefree Euler weights is the finite
convolution of the correction and harmonic coefficients on any prime
exponent matrix. -/
public theorem euler_matrix_convolution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (v : κ → ι → ℕ) (x : κ → ℝ) (α : κ → ι → ℝ) :
    let D (p : κ) := Fintype.piFinset (fun i ↦ Finset.range (v p i + 1))
    (∏ p, squarefreeEulerWeight (α p) (v p)) =
      ∑ e ∈ Fintype.piFinset D,
        (∏ p, squarefreeEulerCorrection (x p) (α p) (e p)) * ∏ p, ∏ i, (x p) ^ (v p i - e p i) := by
  intro D
  classical
  simp only [← Finset.prod_mul_distrib]
  rw [←
    Finset.prod_univ_sum D
      (fun p e ↦ squarefreeEulerCorrection (x p) (α p) e * ∏ i, (x p) ^ (v p i - e i))]
  exact Finset.prod_congr rfl fun p _ ↦ (squarefree_euler_harmonic_conv _ _ (v p)).symm

/-- Expand the concrete reciprocal diagonal denominator as a finite
product convolution over the prime exponent matrix of the input.
Each inner exponent can range only up to the corresponding input
exponent, and the complementary exponent receives the harmonic weight. -/
public theorem maynard_diagonal_euler_conv {ι : Type*} [Fintype ι] [DecidableEq ι] {A B r : ι → ℕ}
    {W R : ℕ} (hr : r ∈ maynardAffineInput A B W R) :
    let P := (∏ i, r i).primeFactors
    let v (p : ↥P) (i : ι) := (r i).factorization p.val
    let D (p : ↥P) := Fintype.piFinset (fun i ↦ Finset.range (v p i + 1))
    1 / (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ) =
      ∑ e ∈ Fintype.piFinset D,
        (∏ p : ↥P,
            squarefreeEulerCorrection (1 / (p.val : ℝ)) (maynardEulerAlpha A B W p.val) (e p)) *
          ∏ p : ↥P, ∏ i, (1 / (p.val : ℝ)) ^ (v p i - e p i) := by
  intro P v D
  rw [maynard_diagonal_weight_euler hr, ← Finset.prod_coe_sort]
  exact euler_matrix_convolution v (fun p ↦ 1 / (p.val : ℝ)) (fun p ↦ maynardEulerAlpha A B W p.val)

/-- At a prime above the cutoff which divides neither the initial modulus
nor the slope and determinant product, every coordinate has the same
diagonal local weight. -/
public theorem maynard_euler_alpha_good {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W : ℕ) {p : ℕ} (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i))
    (hlarge : 2 * Fintype.card ι < p) (hW : W.Coprime p)
    (hbad : ¬p ∣ affineRootBadProduct Finset.univ A B) (i : ι) :
    maynardEulerAlpha A B W p i = 1 / ((p : ℝ) - Fintype.card ι) := by
  have hω := affine_root_count_of_not_dvd Finset.univ A B hp (fun i _ ↦ hAB i) hbad
  rw [Finset.card_univ] at hω
  have hJ : sievePrimeChoices Finset.univ A B p = Finset.univ := by
    apply (Finset.card_eq_iff_eq_univ _).mp
    rw [sieve_prime_choices_card Finset.univ A B hp (fun i _ ↦ hAB i), hω]
  have hi : i ∈ sievePrimeChoices Finset.univ A B p := by
    rw [hJ]
    exact Finset.mem_univ i
  rw [maynardEulerAlpha, ite_eq_left ⟨hlarge, hW, hi⟩, hω]

/-- At a good prime the linear correction saves a square reciprocal.
The harmonic first-order term cancels, leaving a factor depending only
on the number of forms. -/
public theorem maynard_euler_linear_good_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W : ℕ) {p : ℕ} (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i))
    (hlarge : 2 * Fintype.card ι < p) (hW : W.Coprime p)
    (hbad : ¬p ∣ affineRootBadProduct Finset.univ A B) (i : ι) :
    |squarefreeEulerCorrection (1 / p) (maynardEulerAlpha A B W p)
          (fun j ↦ if j = i then 1 else 0)| ≤
      2 * (Fintype.card ι : ℝ) / (p : ℝ) ^ 2 := by
  rw [squarefree_euler_correction_linear, maynard_euler_alpha_good A B W hp hAB hlarge hW hbad]
  let k : ℝ := Fintype.card ι
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hbig : 2 * k < p := by
    dsimp only [k]
    exact_mod_cast hlarge
  have hd : 0 < (p : ℝ) - k := by linarith only [hbig, hk]
  rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one hd (sub_le_self _ hk)))]
  calc
    _ = k / ((p - k) * p) := by
      rw [div_sub_div _ _ hd.ne' hp0.ne']
      congr 1
      ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (mul_pos hd hp0) (pow_pos hp0 _)).mpr
      have h : (p : ℝ) ≤ 2 * (p - k) := by linarith only [hbig]
      nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hk hp0.le)]

/-- At any positive prime the concrete local coefficient is between
zero and twice the harmonic weight. The cutoff makes the retained
denominator at least half the prime. -/
public theorem maynard_euler_alpha_bounds {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W : ℕ) {p : ℕ}
    (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i)) (i : ι) :
    0 ≤ maynardEulerAlpha A B W p i ∧ maynardEulerAlpha A B W p i ≤ 2 * (1 / (p : ℝ)) := by
  classical
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [maynardEulerAlpha]
  split
  · rename_i h
    let w : ℝ := affineSieveRootCount Finset.univ A B p
    have hw := affine_sieve_root_count_le Finset.univ A B hp (fun j _ ↦ hAB j)
    rw [Finset.card_univ] at hw
    have hle : w ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr hw
    have hbig : (2 : ℝ) * Fintype.card ι < p := by exact_mod_cast h.1
    have hd : 0 < (p : ℝ) - w := by linarith only [hbig, hle, hp0]
    refine ⟨div_nonneg zero_le_one hd.le, ?_⟩
    rw [← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ hd hp0).mpr (by linarith only [hbig, hle])
  · exact ⟨le_rfl, mul_nonneg (by norm_num only) (div_nonneg zero_le_one hp0.le)⟩

private theorem harmonic_euler_inv_abs_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    |harmonicEulerInv x n| ≤ x ^ n := by
  cases n with
  | zero => rw [harmonicEulerInv, abs_one, pow_zero]
  | succ n =>
    cases n with
    | zero => rw [harmonicEulerInv, abs_neg, abs_of_nonneg hx, pow_one]
    | succ n =>
      rw [harmonicEulerInv, abs_zero]; exact pow_nonneg hx _

private theorem harmonic_euler_shift_abs_le {x a : ℝ} (hx : 0 ≤ x) (hb : a ≤ 2 * x) (n : ℕ) :
    a * |harmonicEulerInvShift x n| ≤ 2 * x ^ n := by
  cases n with
  | zero =>
    rw [harmonicEulerInvShift, abs_zero, mul_zero, pow_zero, mul_one]; norm_num only
  | succ n =>
    exact
      (mul_le_mul hb (harmonic_euler_inv_abs_le hx n) (abs_nonneg _)
            (mul_nonneg (by norm_num only) hx)).trans_eq
        (by rw [pow_succ', mul_assoc])

/-- Every local correction coefficient is bounded by a constant depending
on the dimension times the harmonic weight of its total degree.
A quadratic or higher term thus has a square reciprocal saving. -/
public theorem squarefree_euler_correction_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ}
    (hx : 0 ≤ x) (α : ι → ℝ) (v : ι → ℕ) (ha : ∀ i, 0 ≤ α i) (hb : ∀ i, α i ≤ 2 * x) :
    |squarefreeEulerCorrection x α v| ≤ (1 + 2 * (Fintype.card ι : ℝ)) * x ^ (∑ i, v i) := by
  have hbase : |∏ i, harmonicEulerInv x (v i)| ≤ ∏ i, x ^ v i := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ harmonic_euler_inv_abs_le hx _
  have hshift (i : ι) :
    |α i * ∏ j, if j = i then harmonicEulerInvShift x (v j) else harmonicEulerInv x (v j)| ≤
      2 * ∏ j, x ^ v j := by
    rw [abs_mul, abs_of_nonneg (ha i), Finset.abs_prod, ←
      Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, ←
      Finset.mul_prod_erase _ (fun j ↦ x ^ v j) (Finset.mem_univ i), ← mul_assoc, ← mul_assoc]
    refine
      mul_le_mul (harmonic_euler_shift_abs_le hx (hb i) (v i))
        (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_)
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        (mul_nonneg (by norm_num only) (pow_nonneg hx _))
    exact (ite_eq_right (Finset.mem_erase.mp hj).1).symm ▸ harmonic_euler_inv_abs_le hx (v j)
  rw [squarefreeEulerCorrection]
  refine LE.le.trans_eq (b := (∏ i, x ^ v i) + ∑ _i : ι, 2 * ∏ j, x ^ v j) ?_ ?_
  · refine (abs_add_le _ _).trans (add_le_add hbase ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hshift i)
  · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.prod_pow_eq_pow_sum]
    ring

/-- A natural exponent vector of total degree one is supported at a
single coordinate. This identifies the linear part of the correction. -/
private theorem exponent_unit_of_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℕ)
    (hs : ∑ i, v i = 1) : ∃ i, v = fun j ↦ if j = i then 1 else 0 := by
  have h : ¬∀ i, v i = 0 := by
    intro h
    rw [Finset.sum_eq_zero (fun i _ ↦ h i)] at hs
    exact Nat.zero_ne_one hs
  obtain ⟨i, hi⟩ := not_forall.mp h
  have hi' : v i = 1 := by
    have hb : v i ≤ 1 :=
      hs ▸ Finset.single_le_sum (f := v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact Nat.le_antisymm hb (Nat.one_le_iff_ne_zero.mpr hi)
  have hz : ∑ j ∈ Finset.univ.erase i, v j = 0 := by
    rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ i), hi'] at hs
    exact Nat.add_left_cancel (hs.trans (Nat.add_zero 1).symm)
  refine ⟨i, funext fun j ↦ ?_⟩
  by_cases hj : j = i
  · rw [ite_eq_left hj, hj, hi']
  · rw [ite_eq_right hj]
    exact
      Nat.le_zero.mp
        (hz ▸
          Finset.single_le_sum (f := v) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))

/-- Bound every nonconstant correction by one harmonic power, saving a
second power when all linear coefficients satisfy the stronger bound.
The ambient dimension bound `k` may exceed the correction dimension. -/
public theorem squarefree_euler_nonconstant_le {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (α : ι → ℝ) (ha : ∀ i, 0 ≤ α i) (hb : ∀ i, α i ≤ 2 * x) {k : ℕ}
    (hk : Fintype.card ι ≤ k) {v : ι → ℕ} (hv : v ≠ 0) (good : Prop) [Decidable good]
    (hlinear :
      good →
        ∀ i,
          |squarefreeEulerCorrection x α (fun j ↦ if j = i then 1 else 0)| ≤
            (1 + 2 * (k : ℝ)) * x ^ 2) :
    |squarefreeEulerCorrection x α v| ≤ (1 + 2 * (k : ℝ)) * x ^ (if good then 2 else 1) := by
  have hbase := squarefree_euler_correction_abs_le hx α v ha hb
  have hcap : (1 + 2 * (Fintype.card ι : ℝ)) ≤ 1 + 2 * (k : ℝ) :=
    add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) zero_le_two) _
  have hbase' := hbase.trans (mul_le_mul_of_nonneg_right hcap (pow_nonneg hx _))
  have hk' : 0 ≤ 1 + 2 * (k : ℝ) :=
    add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _))
  have hs : 1 ≤ ∑ i, v i := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := not_forall.mp (fun h ↦ hv (funext h))
    exact
      (Nat.one_le_iff_ne_zero.mpr hi).trans
        (Finset.single_le_sum (f := v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  by_cases h : good
  · rw [ite_eq_left h]
    rcases eq_or_lt_of_le hs with he | he
    · obtain ⟨i, rfl⟩ := exponent_unit_of_sum_eq_one v he.symm
      exact hlinear h i
    · exact hbase'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx hx' he) hk')
  · rw [ite_eq_right h]
    exact hbase'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx hx' hs) hk')

/-- Bound the absolute mass outside zero by the local pointwise bound
times the size of the exponent box. -/
public theorem squarefree_euler_variation_le {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (α : ι → ℝ) (ha : ∀ i, 0 ≤ α i) (hb : ∀ i, α i ≤ 2 * x) {k : ℕ}
    (hk : Fintype.card ι ≤ k) (good : Prop) [Decidable good]
    (hlinear :
      good →
        ∀ i,
          |squarefreeEulerCorrection x α (fun j ↦ if j = i then 1 else 0)| ≤
            (1 + 2 * (k : ℝ)) * x ^ 2) :
    (∑ v ∈ (Fintype.piFinset (fun _ : ι ↦ Finset.range 3)).erase 0,
        |squarefreeEulerCorrection x α v|) ≤
      3 ^ k * (1 + 2 * (k : ℝ)) * x ^ (if good then 2 else 1) := by
  let D := Fintype.piFinset (fun _ : ι ↦ Finset.range 3)
  let t := (1 + 2 * (k : ℝ)) * x ^ (if good then 2 else 1)
  have ht : 0 ≤ t :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
      (pow_nonneg (hx) _)
  have hcard : ((D.erase 0).card : ℝ) ≤ 3 ^ k := by
    have hc : D.card = 3 ^ Fintype.card ι := by
      simp only [D, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact_mod_cast ((Finset.card_erase_le.trans_eq hc).trans (Nat.pow_le_pow_right (by decide) hk))
  calc
    _ ≤ ∑ _v ∈ D.erase 0, t :=
      Finset.sum_le_sum fun _ hv ↦
        squarefree_euler_nonconstant_le hx hx' α ha hb hk (Finset.mem_erase.mp hv).1 good hlinear
    _ = (D.erase 0).card * t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 ^ k * t := mul_le_mul_of_nonneg_right hcard ht
    _ = _ := by rw [mul_assoc]

/-- Bound each nonconstant correction at any prime. At primes with the
generic root count the linear and higher terms both save two powers.
The weaker bound applies at the remaining primes. -/
public theorem maynard_euler_nonconstant_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W : ℕ) {p : ℕ} (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i)) {v : ι → ℕ} (hv : v ≠ 0)
    (good : Prop) [Decidable good]
    (hg : good → 2 * Fintype.card ι < p ∧ W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) :
    |squarefreeEulerCorrection (1 / (p : ℝ)) (maynardEulerAlpha A B W p) v| ≤
      (1 + 2 * (Fintype.card ι : ℝ)) * (1 / (p : ℝ)) ^ (if good then 2 else 1) := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hx : 0 ≤ (1 : ℝ) / p := one_div_nonneg.mpr hp'.le
  have hx' : (1 : ℝ) / p ≤ 1 :=
    (div_le_iff₀ hp').mpr
      (by
        rw [one_mul]; exact_mod_cast hp.one_lt.le)
  have hα := maynard_euler_alpha_bounds A B W hp hAB
  refine
    squarefree_euler_nonconstant_le hx hx' _ (fun i ↦ (hα i).1) (fun i ↦ (hα i).2) le_rfl hv good ?_
  intro h i
  obtain ⟨hsize, hW, hbad⟩ := hg h
  rw [one_div_pow, mul_one_div]
  exact
    (maynard_euler_linear_good_le A B W hp hAB hsize hW hbad i).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_nonneg hp'.le _))

/-- The absolute mass away from the zero vector is bounded by the size
of the exponent box times the pointwise bound. -/
public theorem maynard_euler_variation_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W : ℕ) {p : ℕ} (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i)) (good : Prop) [Decidable good]
    (hg : good → 2 * Fintype.card ι < p ∧ W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) :
    (∑ v ∈ (Fintype.piFinset (fun _ : ι ↦ Finset.range 3)).erase 0,
        |squarefreeEulerCorrection (1 / (p : ℝ)) (maynardEulerAlpha A B W p) v|) ≤
      3 ^ Fintype.card ι * (1 + 2 * (Fintype.card ι : ℝ)) *
        (1 / (p : ℝ)) ^ (if good then 2 else 1) := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hx : 0 ≤ (1 : ℝ) / p := one_div_nonneg.mpr hp'.le
  have hx' : (1 : ℝ) / p ≤ 1 :=
    (div_le_iff₀ hp').mpr
      (by
        rw [one_mul]; exact_mod_cast hp.one_lt.le)
  have hα := maynard_euler_alpha_bounds A B W hp hAB
  refine squarefree_euler_variation_le hx hx' _ (fun i ↦ (hα i).1) (fun i ↦ (hα i).2) le_rfl good ?_
  intro h i
  obtain ⟨hsize, hW, hbad⟩ := hg h
  rw [one_div_pow, mul_one_div]
  exact
    (maynard_euler_linear_good_le A B W hp hAB hsize hW hbad i).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_nonneg hp'.le _))

/-- A finite product distribution factors after summing one local cost.
The cost is incorporated in the factor at the indicated coordinate. -/
public theorem euler_weighted_factor {κ τ : Type*} [Fintype κ] [DecidableEq κ] (D : κ → Finset τ)
    (a b : κ → τ → ℝ) (p : κ) :
    (∑ v ∈ Fintype.piFinset D, (∏ q, a q (v q)) * b p (v p)) =
      (∑ t ∈ D p, a p t * b p t) * ∏ q ∈ Finset.univ.erase p, ∑ t ∈ D q, a q t := by
  let c (q : κ) (t : τ) := if q = p then a q t * b q t else a q t
  have hc (v : κ → τ) : (∏ q, a q (v q)) * b p (v p) = ∏ q, c q (v q) := by
    rw [← Finset.mul_prod_erase _ (fun q ↦ a q (v q)) (Finset.mem_univ p), ←
      Finset.mul_prod_erase _ (fun q ↦ c q (v q)) (Finset.mem_univ p)]
    have h : (∏ q ∈ Finset.univ.erase p, c q (v q)) = ∏ q ∈ Finset.univ.erase p, a q (v q) :=
      Finset.prod_congr rfl fun q hq ↦ ite_eq_right (Finset.mem_erase.mp hq).1
    rw [h]
    change _ = (if p = p then a p (v p) * b p (v p) else a p (v p)) * _
    rw [ite_eq_left rfl, mul_right_comm]
  simp only [hc]
  rw [← Finset.prod_univ_sum D c, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
  congr 1
  · exact Finset.sum_congr rfl (fun t _ ↦ ite_eq_left rfl)
  · exact
      Finset.prod_congr rfl
        (fun q hq ↦ Finset.sum_congr rfl fun t _ ↦ ite_eq_right (Finset.mem_erase.mp hq).1)

/-- A finite product distribution with local mass at most `1 + δ`
and first moment at most `m` has total first moment at most
`exp (Σ δ) · Σ m`. The mass bound comes from `1 + δ ≤ exp δ`. -/
public theorem euler_product_moment_le {κ τ : Type*} [Fintype κ] [DecidableEq κ] (D : κ → Finset τ)
    (a b : κ → τ → ℝ) (δ m : κ → ℝ) (ha : ∀ p t, 0 ≤ a p t) (hb : ∀ p t, 0 ≤ b p t)
    (hδ : ∀ p, 0 ≤ δ p) (hmass : ∀ p, (∑ t ∈ D p, a p t) ≤ 1 + δ p)
    (hm : ∀ p, (∑ t ∈ D p, a p t * b p t) ≤ m p) :
    (∑ v ∈ Fintype.piFinset D, (∏ q, a q (v q)) * ∑ p, b p (v p)) ≤
      Real.exp (∑ p, δ p) * ∑ p, m p := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [mul_comm (Real.exp _) (m p)]
  rw [euler_weighted_factor]
  have hprod : (∏ q ∈ Finset.univ.erase p, ∑ t ∈ D q, a q t) ≤ Real.exp (∑ q, δ q) := by
    calc
      _ ≤ ∏ q ∈ Finset.univ.erase p, Real.exp (δ q) :=
        Finset.prod_le_prod₀ (fun q _ ↦ Finset.sum_nonneg (fun t _ ↦ ha q t)) fun q _ ↦
          (hmass q).trans ((add_comm 1 (δ q)) ▸ Real.add_one_le_exp (δ q))
      _ = Real.exp (∑ q ∈ Finset.univ.erase p, δ q) := (Real.exp_sum _ _).symm
      _ ≤ _ :=
        Real.exp_le_exp.mpr
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun q _ _ ↦ hδ q))
  exact
    mul_le_mul (hm p) hprod (Finset.prod_nonneg fun q _ ↦ Finset.sum_nonneg (fun t _ ↦ ha q t))
      ((Finset.sum_nonneg fun t _ ↦ mul_nonneg (ha p t) (hb p t)).trans (hm p))

/-- Transfer bounds on the mass of nonzero local corrections to the
absolute first logarithmic moment of their product. The upper bound
`k` on dimension controls the logarithmic cost at each prime. -/
public theorem squarefree_euler_log_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Finset ℕ)
    (α : ℕ → ι → ℝ) (δ : ↥P → ℝ) {k : ℕ} (hk : Fintype.card ι ≤ k) (hδ : ∀ p, 0 ≤ δ p)
    (hvar :
      ∀ p : ↥P,
        (∑ v ∈ (Fintype.piFinset (fun _ : ι ↦ Finset.range 3)).erase 0,
            |squarefreeEulerCorrection (1 / (p.val : ℝ)) (α p.val) v|) ≤
          δ p) :
    let D := Fintype.piFinset (fun _ : ι ↦ Finset.range 3)
    let C (p : ↥P) (v : ι → ℕ) := squarefreeEulerCorrection (1 / (p.val : ℝ)) (α p.val) v
    (∑ v ∈ Fintype.piFinset (fun _ : ↥P ↦ D),
        |∏ p, C p (v p)| * ∑ p, Real.log p.val * (∑ i, (v p i : ℝ))) ≤
      Real.exp (∑ p, δ p) * ∑ p, (2 * k * Real.log p.val) * δ p := by
  intro D C
  classical
  let b (p : ↥P) (v : ι → ℕ) := Real.log p.val * ∑ i, (v i : ℝ)
  let Bp (p : ↥P) := 2 * (k : ℝ) * Real.log p.val
  have hlog (p : ↥P) : 0 ≤ Real.log p.val := Real.log_natCast_nonneg _
  have hcost (p : ↥P) : ∀ v, 0 ≤ b p v := fun v ↦
    mul_nonneg (hlog p) (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (v i))
  have hcost' (p : ↥P) {v : ι → ℕ} (hv : v ∈ D) : b p v ≤ Bp p := by
    dsimp only [b, Bp]
    rw [mul_comm (Real.log p.val)]
    refine mul_le_mul_of_nonneg_right ?_ (hlog p)
    calc
      _ ≤ ∑ _i : ι, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by
          have hi := Finset.mem_range.mp (Fintype.mem_piFinset.mp hv i)
          exact_mod_cast Nat.le_of_lt_succ hi
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) zero_le_two
  have hzero : (0 : ι → ℕ) ∈ D :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (by decide : 0 < 3)
  have hC (p : ↥P) : C p 0 = 1 := squarefree_euler_correction_one _ _
  have hmass (p : ↥P) : (∑ v ∈ D, |C p v|) ≤ 1 + δ p := by
    rw [← Finset.add_sum_erase D (fun v ↦ |C p v|) hzero, hC, abs_one]
    exact add_le_add_right (hvar p) 1
  have hm (p : ↥P) : (∑ v ∈ D, |C p v| * b p v) ≤ Bp p * δ p := by
    rw [← Finset.add_sum_erase D (fun v ↦ |C p v| * b p v) hzero]
    simp only [b, Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, mul_zero, zero_add]
    calc
      _ ≤ ∑ v ∈ D.erase 0, |C p v| * Bp p :=
        Finset.sum_le_sum fun v hv ↦
          mul_le_mul_of_nonneg_left (hcost' p (Finset.mem_erase.mp hv).2) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul, mul_comm (Bp p) (δ p)]
        exact
          mul_le_mul_of_nonneg_right (hvar p)
            (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (hlog p))
  simp only [Finset.abs_prod]
  exact
    euler_product_moment_le (fun _ ↦ D) (fun p v ↦ |C p v|) b δ (fun p ↦ Bp p * δ p)
      (fun _ _ ↦ abs_nonneg _) hcost hδ hmass hm

/-- Bound the absolute first logarithmic moment of the finite correction
over any set of primes. Here the logarithmic cost is the sum of the
coordinate logarithms, with each prime counted at its total exponent. -/
public theorem maynard_euler_log_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W : ℕ) (hAB : ∀ i, (A i).Coprime (B i)) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (good : ℕ → Prop) [DecidablePred good]
    (hg :
      ∀ p,
        good p → 2 * Fintype.card ι < p ∧ W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) :
    let D := Fintype.piFinset (fun _ : ι ↦ Finset.range 3)
    let C (p : ↥P) (v : ι → ℕ) :=
      squarefreeEulerCorrection (1 / (p.val : ℝ)) (maynardEulerAlpha A B W p.val) v
    let δ (p : ↥P) :=
      3 ^ Fintype.card ι * (1 + 2 * (Fintype.card ι : ℝ)) *
        (1 / (p.val : ℝ)) ^ (if good p.val then 2 else 1)
    (∑ v ∈ Fintype.piFinset (fun _ : ↥P ↦ D),
        |∏ p, C p (v p)| * ∑ p, Real.log p.val * (∑ i, (v p i : ℝ))) ≤
      Real.exp (∑ p, δ p) * ∑ p, (2 * Fintype.card ι * Real.log p.val) * δ p := by
  intro D C δ
  refine
    squarefree_euler_log_moment_le P (maynardEulerAlpha A B W) δ le_rfl ?_
      (fun p ↦ maynard_euler_variation_le A B W (hP _ p.property) hAB (good p.val) (hg p.val))
  intro p
  exact
    mul_nonneg
      (mul_nonneg (pow_nonneg (by norm_num only : (0 : ℝ) ≤ 3) _)
        (add_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _))))
      (pow_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) _)

/-- In a finite signed correction sum, freeze the profile at a base
point. The error is bounded by its Lipschitz constant times the absolute
logarithmic moment; the frozen term uses the signed Euler product. -/
public theorem maynard_euler_profile_error {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W : ℕ) (hAB : ∀ i, (A i).Coprime (B i)) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (good : ℕ → Prop) [DecidablePred good]
    (hg :
      ∀ p,
        good p → 2 * Fintype.card ι < p ∧ W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B)
    (F : (ι → ℝ) → ℝ) (u : ι → ℝ) {L K : ℝ} (hL : 0 < L) (hK : 0 ≤ K) (hu : 0 ≤ u)
    (hF : ∀ x y, 0 ≤ x → 0 ≤ y → |F x - F y| ≤ K * ∑ i, |x i - y i|) :
    let D := Fintype.piFinset (fun _ : ι ↦ Finset.range 3)
    let C (p : ↥P) (v : ι → ℕ) :=
      squarefreeEulerCorrection (1 / (p.val : ℝ)) (maynardEulerAlpha A B W p.val) v
    let δ (p : ↥P) :=
      3 ^ Fintype.card ι * (1 + 2 * (Fintype.card ι : ℝ)) *
        (1 / (p.val : ℝ)) ^ (if good p.val then 2 else 1)
    |(∑ v ∈ Fintype.piFinset (fun _ : ↥P ↦ D),
            (∏ p, C p (v p)) * F (fun i ↦ u i + (∑ p, Real.log p.val * v p i) / L)) -
          (∏ p : ↥P, ∑ t ∈ D, C p t) * F u| ≤
      K / L * (Real.exp (∑ p, δ p) * ∑ p, (2 * Fintype.card ι * Real.log p.val) * δ p) := by
  intro D C δ
  classical
  let S := Fintype.piFinset (fun _ : ↥P ↦ D)
  let c (v : ↥P → ι → ℕ) := ∏ p, C p (v p)
  let w (v : ↥P → ι → ℕ) (i : ι) := (∑ p, Real.log p.val * v p i) / L
  let m (v : ↥P → ι → ℕ) := ∑ p, Real.log p.val * ∑ i, (v p i : ℝ)
  have hw (v : ↥P → ι → ℕ) (i : ι) : 0 ≤ w v i := by
    exact
      div_nonneg
        (Finset.sum_nonneg fun p _ ↦
          mul_nonneg (Real.log_nonneg (by exact_mod_cast (hP _ p.property).one_lt.le))
            (Nat.cast_nonneg _))
        hL.le
  have hsum (v : ↥P → ι → ℕ) : (∑ i, w v i) = m v / L := by
    dsimp only [w, m]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hf (v : ↥P → ι → ℕ) : |F (fun i ↦ u i + w v i) - F u| ≤ K / L * m v := by
    have h := hF (fun i ↦ u i + w v i) u (fun i ↦ add_nonneg (hu i) (hw v i)) hu
    have habs (i : ι) : |w v i| = w v i := abs_of_nonneg (hw v i)
    simp only [add_sub_cancel_left, habs, hsum] at h
    exact h.trans_eq (by rw [mul_div_left_comm, mul_comm])
  change |(∑ v ∈ S, c v * F (fun i ↦ u i + w v i)) - (∏ p : ↥P, ∑ t ∈ D, C p t) * F u| ≤ _
  rw [Finset.prod_univ_sum (fun _ : ↥P ↦ D) C, Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ S, |c v * F (fun i ↦ u i + w v i) - c v * F u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ S, K / L * (|c v| * m v) :=
      Finset.sum_le_sum fun v _ ↦ by
        rw [← mul_sub, abs_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hf v) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact
        mul_le_mul_of_nonneg_left (maynard_euler_log_moment_le A B W hAB P hP good hg)
          (div_nonneg hK hL.le)

/-- For the concrete squared logarithmic profile, adjoining the prime
correction exponents to a positive tuple changes its signed sum by the
first logarithmic moment divided by the logarithm of the sieve scale. -/
public theorem maynard_euler_sample_error_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] :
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
                      ∀ (r : ι → ℕ),
                        (∀ i, 0 < r i) →
                          let D := Fintype.piFinset (fun _ : ι ↦ Finset.range 3)
                          let C (p : ↥P) (v : ι → ℕ) :=
                            squarefreeEulerCorrection (1 / (p.val : ℝ))
                              (maynardEulerAlpha A B W p.val) v
                          let δ (p : ↥P) :=
                            3 ^ Fintype.card ι * (1 + 2 * (Fintype.card ι : ℝ)) *
                              (1 / (p.val : ℝ)) ^ (if good p.val then 2 else 1)
                          |(∑ v ∈ Fintype.piFinset (fun _ : ↥P ↦ D),
                                  (∏ p, C p (v p)) *
                                    maynardLogSample R (fun i ↦ r i * ∏ p : ↥P, p.val ^ v p i) ^
                                      2) -
                                (∏ p : ↥P, ∑ t ∈ D, C p t) * maynardLogSample R r ^ 2| ≤
                            (K : ℝ) / Real.log R *
                              (Real.exp (∑ p, δ p) *
                                ∑ p, (2 * Fintype.card ι * Real.log p.val) * δ p) := by
  obtain ⟨K, hK⟩ := maynard_profile_sq_l1 (ι := ι)
  refine ⟨K, ?_⟩
  intro A B W hAB P hP good _ hg R hR r hr D C δ
  let u (i : ι) := Real.log (r i) / Real.log R
  have hR' : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR)
  have hu : 0 ≤ u := fun i ↦ div_nonneg (Real.log_nonneg (by exact_mod_cast hr i)) hR'.le
  have hsample (v : ↥P → ι → ℕ) :
    maynardLogSample R (fun i ↦ r i * ∏ p : ↥P, p.val ^ v p i) =
      maynardProfile (fun i ↦ u i + (∑ p : ↥P, Real.log p.val * v p i) / Real.log R) := by
    refine congrArg maynardProfile (funext fun i ↦ ?_)
    have hp (p : ↥P) : (p.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP _ p.property).ne_zero
    simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
    rw [Real.log_mul (Nat.cast_ne_zero.mpr (hr i).ne')
        (Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (hp p)),
      Real.log_prod (fun p _ ↦ pow_ne_zero (v p i) (hp p)), add_div]
    simp only [Real.log_pow, mul_comm (Real.log _), u]
  simp only [hsample]
  exact
    maynard_euler_profile_error A B W hAB P hP good hg (fun x ↦ maynardProfile x ^ 2) u hR'
      K.coe_nonneg hu hK

/-- Specialize the uniform comparison to fixed affine data and a
fixed finite prime set. -/
public theorem maynard_euler_sample_error {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W : ℕ) (hAB : ∀ i, (A i).Coprime (B i)) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (good : ℕ → Prop) [DecidablePred good]
    (hg :
      ∀ p,
        good p → 2 * Fintype.card ι < p ∧ W.Coprime p ∧ ¬p ∣ affineRootBadProduct Finset.univ A B) :
    ∃ K : NNReal,
      ∀ {R : ℕ},
        1 < R →
          ∀ (r : ι → ℕ),
            (∀ i, 0 < r i) →
              let D := Fintype.piFinset (fun _ : ι ↦ Finset.range 3)
              let C (p : ↥P) (v : ι → ℕ) :=
                squarefreeEulerCorrection (1 / (p.val : ℝ)) (maynardEulerAlpha A B W p.val) v
              let δ (p : ↥P) :=
                3 ^ Fintype.card ι * (1 + 2 * (Fintype.card ι : ℝ)) *
                  (1 / (p.val : ℝ)) ^ (if good p.val then 2 else 1)
              |(∑ v ∈ Fintype.piFinset (fun _ : ↥P ↦ D),
                      (∏ p, C p (v p)) *
                        maynardLogSample R (fun i ↦ r i * ∏ p : ↥P, p.val ^ v p i) ^ 2) -
                    (∏ p : ↥P, ∑ t ∈ D, C p t) * maynardLogSample R r ^ 2| ≤
                (K : ℝ) / Real.log R *
                  (Real.exp (∑ p, δ p) * ∑ p, (2 * Fintype.card ι * Real.log p.val) * δ p) := by
  obtain ⟨K, hK⟩ := maynard_euler_sample_error_uniform (ι := ι)
  exact ⟨K, hK A B W hAB P hP good hg⟩

end PseudoPrime.AnalyticNumberTheory.AGP
