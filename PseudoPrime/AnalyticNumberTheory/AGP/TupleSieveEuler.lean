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
@[expose] public def harmonicEulerInv (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -x
  | _ + 2 => 0

/-- The inverse coefficients shifted by one exponent. This term is used
when the squarefree weight assigns the prime to one coordinate. -/
@[expose] public def harmonicEulerInvShift (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => harmonicEulerInv x n

/-- Convolution of the inverse step with the geometric weight recovers
the indicator of exponent zero. -/
public theorem harmonic_euler_inv_sum (x : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), harmonicEulerInv x j * x ^ (m - j)) =
      if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp only [Nat.zero_add, Finset.sum_range_one, harmonicEulerInv, Nat.sub_zero,
      pow_zero, mul_one, ite_true]
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [harmonicEulerInv, zero_mul, Finset.sum_const_zero, zero_add,
      Nat.add_sub_cancel, Nat.sub_zero, one_mul, Nat.succ_ne_zero, ite_false, pow_succ, neg_mul]
    rw [mul_comm (x ^ m) x, neg_add_cancel]

/-- Convolution of the shifted inverse step recovers the indicator of
exponent one. -/
public theorem harmonic_euler_inv_shift_sum (x : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), harmonicEulerInvShift x j * x ^ (m - j)) =
      if m = 1 then 1 else 0 := by
  cases m with
  | zero => simp only [Nat.zero_add, Finset.sum_range_one, harmonicEulerInvShift, zero_mul,
      Nat.zero_ne_one, ite_false]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [harmonicEulerInvShift, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub,
      harmonic_euler_inv_sum, Nat.succ.injEq]

/-- The nonzero exponent patterns of a squarefree product are the zero
tuple and a single exponent one. The coefficient `α i` is the weight
if coordinate `i` receives the prime, and zero if it is ineligible. -/
@[expose] public noncomputable def squarefreeEulerWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (v : ι → ℕ) : ℝ := (∏ i, if v i = 0 then 1 else 0) +
    ∑ i, α i * ∏ j, if v j = (if j = i then 1 else 0) then 1 else 0

/-- Multiply the squarefree local weight by the inverse of the harmonic
weight in each coordinate. The first term corresponds to the prime
being absent, and a shifted inverse contributes for each allowed position. -/
@[expose] public noncomputable def squarefreeEulerCorrection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ℝ) (α : ι → ℝ) (v : ι → ℕ) : ℝ := (∏ i, harmonicEulerInv x (v i)) +
    ∑ i, α i * ∏ j, (if j = i then harmonicEulerInvShift x (v j) else harmonicEulerInv x (v j))

/-- Convolution of a product of scalar weights with the product harmonic
weight splits into the scalar convolutions. All exponent sums are finite. -/
private theorem harmonic_box_conv_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ℝ) (f : ι → ℕ → ℝ) (v : ι → ℕ) :
    (∑ w ∈ Fintype.piFinset (fun i ↦ Finset.range (v i + 1)),
      (∏ i, f i (w i)) * ∏ i, x ^ (v i - w i)) =
      ∏ i, ∑ j ∈ Finset.range (v i + 1), f i j * x ^ (v i - j) := by
  simp only [← Finset.prod_mul_distrib]
  exact (Finset.prod_univ_sum (fun i ↦ Finset.range (v i + 1))
    (fun i j ↦ f i j * x ^ (v i - j))).symm

/-- The squarefree local weight is exactly the harmonic convolution of
its signed Euler correction. This identity includes exclusion of repeated
or shared prime factors through the correction coefficients. -/
public theorem squarefree_euler_harmonic_conv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ℝ) (α : ι → ℝ) (v : ι → ℕ) :
    (∑ w ∈ Fintype.piFinset (fun i ↦ Finset.range (v i + 1)),
      squarefreeEulerCorrection x α w * ∏ i, x ^ (v i - w i)) =
      squarefreeEulerWeight α v := by
  let D := Fintype.piFinset (fun i ↦ Finset.range (v i + 1))
  let G (w : ι → ℕ) := ∏ i, x ^ (v i - w i)
  let H (j : ι) (n : ℕ) := harmonicEulerInv x n
  let H' (i j : ι) (n : ℕ) := if j = i then harmonicEulerInvShift x n else H j n
  have hprod :
      (∑ w ∈ D, (∏ j, H j (w j)) * G w) = ∏ j, if v j = 0 then 1 else 0 := by
    rw [harmonic_box_conv_prod x H v]
    exact Finset.prod_congr rfl fun j _ ↦ harmonic_euler_inv_sum x (v j)
  have hshift (i : ι) : (∑ w ∈ D, (∏ j, H' i j (w j)) * G w) =
      ∏ j, if v j = (if j = i then 1 else 0) then 1 else 0 := by
    rw [harmonic_box_conv_prod x (H' i) v]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases h : j = i
    · simpa only [H', ite_eq_left h] using harmonic_euler_inv_shift_sum x (v j)
    · simpa only [H', H, ite_eq_right h] using harmonic_euler_inv_sum x (v j)
  calc
    _ = (∑ w ∈ D, (∏ j, H j (w j)) * G w) +
        ∑ i, α i * ∑ w ∈ D, (∏ j, H' i j (w j)) * G w := by
      simp only [squarefreeEulerCorrection, D, G, H, H', add_mul, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm (s := D)]
    _ = _ := by simp only [hprod, hshift, squarefreeEulerWeight]

/-- The correction is supported on exponent vectors with each entry at
most two. This includes the repeated-prime terms needed for cancellation. -/
public theorem squarefree_euler_correction_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ℝ) (α : ι → ℝ) (v : ι → ℕ) {i : ι} (hi : 2 < v i) :
    squarefreeEulerCorrection x α v = 0 := by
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
public theorem squarefree_euler_correction_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ℝ) (α : ι → ℝ) : squarefreeEulerCorrection x α (fun _ ↦ 0) = 1 := by
  rw [squarefreeEulerCorrection]
  simp only [harmonicEulerInv, harmonicEulerInvShift, Finset.prod_const_one]
  have h : (∑ i, α i * ∏ j, if j = i then (0 : ℝ) else 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.prod_eq_zero (f := fun j ↦ if j = i then (0 : ℝ) else 1)
      (Finset.mem_univ i) (ite_eq_left rfl), mul_zero]
  rw [h, add_zero]

/-- At a single exponent one the correction is the difference between
the local sieve weight and the harmonic weight of the prime. -/
public theorem squarefree_euler_correction_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ℝ) (α : ι → ℝ) (i : ι) :
    squarefreeEulerCorrection x α (fun j ↦ if j = i then 1 else 0) = α i - x := by
  have hprod : (∏ j, harmonicEulerInv x (if j = i then 1 else 0)) = -x := by
    refine (Finset.prod_eq_single i (fun j _ hj ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ i)).elim)).trans ?_
    · rw [ite_eq_right hj, harmonicEulerInv]
    · rw [ite_eq_left rfl, harmonicEulerInv]
  have hsum : (∑ l, α l * ∏ j, if j = l
      then harmonicEulerInvShift x (if j = i then 1 else 0)
      else harmonicEulerInv x (if j = i then 1 else 0)) = α i := by
    rw [Finset.sum_eq_single i (fun l _ hl ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim)]
    · have hp : (∏ j, if j = i
          then harmonicEulerInvShift x (if j = i then 1 else 0)
          else harmonicEulerInv x (if j = i then 1 else 0)) = 1 := by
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
public theorem squarefree_euler_correction_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ℝ) (α : ι → ℝ) :
    (∑ v ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range 3), squarefreeEulerCorrection x α v) =
      (1 + ∑ i, α i) * (1 - x) ^ Fintype.card ι := by
  let D := Fintype.piFinset (fun _ : ι ↦ Finset.range 3)
  have hbase : (∑ j ∈ Finset.range 3, harmonicEulerInv x j) = 1 - x := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      harmonicEulerInv, add_zero, zero_add, sub_eq_add_neg]
  have hshift : (∑ j ∈ Finset.range 3, harmonicEulerInvShift x j) = 1 - x := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, harmonicEulerInvShift,
      harmonicEulerInv, zero_add, sub_eq_add_neg]
  have hb :
      (∑ v ∈ D, ∏ j, harmonicEulerInv x (v j)) = (1 - x) ^ Fintype.card ι := by
    rw [← Finset.prod_univ_sum (fun _ : ι ↦ Finset.range 3) (fun _ j ↦ harmonicEulerInv x j),
      hbase, Finset.prod_const, Finset.card_univ]
  have hs (i : ι) :
      (∑ v ∈ D, ∏ j, if j = i then harmonicEulerInvShift x (v j) else harmonicEulerInv x (v j)) =
        (1 - x) ^ Fintype.card ι := by
    rw [← Finset.prod_univ_sum (fun _ : ι ↦ Finset.range 3)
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
public theorem squarefree_euler_weight_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (v : ι → ℕ) :
    squarefreeEulerWeight α v = (if v = 0 then 1 else 0) +
      ∑ i, if v = (fun j ↦ if j = i then 1 else 0) then α i else 0 := by
  have h (w : ι → ℕ) : (∏ j, if v j = w j then (1 : ℝ) else 0) =
      if v = w then 1 else 0 := by
    by_cases hv : v = w
    · simp only [hv, ite_true, Finset.prod_const_one]
    · rw [ite_eq_right hv]
      have h' : ¬ ∀ j, v j = w j := fun h ↦ hv (funext h)
      obtain ⟨j, hj⟩ := not_forall.mp h'
      exact Finset.prod_eq_zero (f := fun j ↦ if v j = w j then (1 : ℝ) else 0)
        (Finset.mem_univ j) (ite_eq_right hj)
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
@[expose] public noncomputable def maynardEulerAlpha {ι : Type*} [Fintype ι]
    (A B : ι → ℕ) (W p : ℕ) (i : ι) : ℝ := by
  classical
  exact if 2 * Fintype.card ι < p ∧ W.Coprime p ∧ i ∈ sievePrimeChoices Finset.univ A B p
    then 1 / ((p : ℝ) - affineSieveRootCount Finset.univ A B p) else 0

/-- The actual local diagonal coefficients sum to the number of root
residues divided by the local denominator, provided the prime is allowed
by the initial modulus and cutoff. -/
public theorem maynard_euler_alpha_sum {ι : Type*} [Fintype ι]
    (A B : ι → ℕ) (W : ℕ) {p : ℕ} (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i))
    (hlarge : 2 * Fintype.card ι < p) (hW : W.Coprime p) :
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
    _ = _ := congrArg (fun n : ℕ ↦ (n : ℝ) / ((p : ℝ) - ω))
      (sieve_prime_choices_card Finset.univ A B hp (fun i _ ↦ hAB i))

/-- The Euler correction has the usual normalized local mass
`(1 + ω(p)/(p-ω(p))) (1-1/p)^k` at an allowed prime. -/
public theorem maynard_euler_correction_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (W : ℕ) {p : ℕ} (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i))
    (hlarge : 2 * Fintype.card ι < p) (hW : W.Coprime p) :
    let ω := (affineSieveRootCount Finset.univ A B p : ℝ)
    (∑ v ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range 3),
      squarefreeEulerCorrection (1 / p) (maynardEulerAlpha A B W p) v) =
      (1 + ω / ((p : ℝ) - ω)) * (1 - (1 : ℝ) / p) ^ Fintype.card ι := by
  intro ω
  rw [squarefree_euler_correction_mass, maynard_euler_alpha_sum A B W hp hAB hlarge hW]

/-- At a unit exponent vector the squarefree local weight is the
coefficient of that coordinate. -/
public theorem squarefree_euler_weight_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (i : ι) :
    squarefreeEulerWeight α (fun j ↦ if j = i then 1 else 0) = α i := by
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
    (fun h ↦ (h (Finset.mem_univ i)).elim), ite_eq_left rfl]

private theorem maynard_input_prime_data {ι : Type*} [Fintype ι]
    {A B r : ι → ℕ} {W R : ℕ} (hr : r ∈ maynardAffineInput A B W R) :
    Squarefree (∏ i, r i) ∧
      (∀ p ∈ (∏ i, r i).primeFactors, 2 * Fintype.card ι < p) ∧
      ∀ i, W.Coprime (r i) := by
  classical
  obtain ⟨_, hsq, _, hp, hW⟩ := Finset.mem_filter.mp hr
  exact ⟨hsq, hp, fun i ↦ (hW i).1⟩

/-- At each prime of an admissible squarefree tuple, the local weight
recovers the reciprocal root-count denominator. Exactly one coordinate
contains the prime, and that coordinate is eligible. -/
public theorem maynard_euler_weight_on_input {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B r : ι → ℕ} {W R p : ℕ} (hr : r ∈ maynardAffineInput A B W R)
    (hp : p ∈ (∏ i, r i).primeFactors) :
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
      exact h (Option.some.inj ((tuple_prime_coordinate_eq hs hj).symm.trans
        (tuple_prime_coordinate_eq hs him)))
  rw [he, squarefree_euler_weight_unit, maynardEulerAlpha]
  rw [ite_eq_left ⟨hlarge p hp, (hW i).of_dvd_right hi, maynard_input_prime_choice hr him⟩]

/-- The finite diagonal weight is a product of local squarefree weights
over the primes of the tuple product. In particular the diagonal sum can
use the Euler corrections without changing its normalization. -/
public theorem maynard_diagonal_weight_euler {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B r : ι → ℕ} {W R : ℕ} (hr : r ∈ maynardAffineInput A B W R) :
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

/-- Expand the concrete reciprocal diagonal denominator as a finite
product convolution over the prime exponent matrix of the input.
Each inner exponent can range only up to the corresponding input
exponent, and the complementary exponent receives the harmonic weight. -/
public theorem maynard_diagonal_euler_conv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B r : ι → ℕ} {W R : ℕ} (hr : r ∈ maynardAffineInput A B W R) :
    let P := (∏ i, r i).primeFactors
    let v (p : ↥P) (i : ι) := (r i).factorization p.val
    let D (p : ↥P) := Fintype.piFinset (fun i ↦ Finset.range (v p i + 1))
    1 / (sieveLocalDenom (affineSieveRootCount Finset.univ A B) (∏ i, r i) : ℝ) =
      ∑ e ∈ Fintype.piFinset D,
        (∏ p : ↥P,
          squarefreeEulerCorrection (1 / (p.val : ℝ)) (maynardEulerAlpha A B W p.val) (e p)) *
          ∏ p : ↥P, ∏ i, (1 / (p.val : ℝ)) ^ (v p i - e p i) := by
  intro P v D
  let C (p : ↥P) (e : ι → ℕ) :=
    squarefreeEulerCorrection (1 / (p.val : ℝ)) (maynardEulerAlpha A B W p.val) e
  let H (p : ↥P) (e : ι → ℕ) := ∏ i, (1 / (p.val : ℝ)) ^ (v p i - e i)
  rw [maynard_diagonal_weight_euler hr, ← Finset.prod_coe_sort]
  change (∏ p : ↥P, squarefreeEulerWeight (maynardEulerAlpha A B W p.val) (v p)) =
    ∑ e ∈ Fintype.piFinset D, (∏ p, C p (e p)) * ∏ p, H p (e p)
  simp only [← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum D (fun p e ↦ C p e * H p e)]
  exact Finset.prod_congr rfl fun p _ ↦ (squarefree_euler_harmonic_conv _ _ (v p)).symm

/-- At a prime above the cutoff which divides neither the initial modulus
nor the slope and determinant product, every coordinate has the same
diagonal local weight. -/
public theorem maynard_euler_alpha_good {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (W : ℕ) {p : ℕ} (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i))
    (hlarge : 2 * Fintype.card ι < p) (hW : W.Coprime p)
    (hbad : ¬ p ∣ affineRootBadProduct Finset.univ A B) (i : ι) :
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
public theorem maynard_euler_linear_good_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (W : ℕ) {p : ℕ} (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i))
    (hlarge : 2 * Fintype.card ι < p) (hW : W.Coprime p)
    (hbad : ¬ p ∣ affineRootBadProduct Finset.univ A B) (i : ι) :
    |squarefreeEulerCorrection (1 / p) (maynardEulerAlpha A B W p)
      (fun j ↦ if j = i then 1 else 0)| ≤ 2 * (Fintype.card ι : ℝ) / (p : ℝ) ^ 2 := by
  rw [squarefree_euler_correction_linear, maynard_euler_alpha_good A B W hp hAB hlarge hW hbad]
  let k : ℝ := Fintype.card ι
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hbig : 2 * k < p := by
    dsimp only [k]
    exact_mod_cast hlarge
  have hd : 0 < (p : ℝ) - k := by linarith only [hbig, hk]
  rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one hd
    (sub_le_self _ hk)))]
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
public theorem maynard_euler_alpha_bounds {ι : Type*} [Fintype ι]
    (A B : ι → ℕ) (W : ℕ) {p : ℕ} (hp : p.Prime) (hAB : ∀ i, (A i).Coprime (B i)) (i : ι) :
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
    | succ n => rw [harmonicEulerInv, abs_zero]; exact pow_nonneg hx _

private theorem harmonic_euler_shift_abs_le {x a : ℝ} (hx : 0 ≤ x) (hb : a ≤ 2 * x)
    (n : ℕ) : a * |harmonicEulerInvShift x n| ≤ 2 * x ^ n := by
  cases n with
  | zero => rw [harmonicEulerInvShift, abs_zero, mul_zero, pow_zero, mul_one]; norm_num only
  | succ n =>
    exact (mul_le_mul hb (harmonic_euler_inv_abs_le hx n) (abs_nonneg _)
      (mul_nonneg (by norm_num only) hx)).trans_eq (by rw [pow_succ', mul_assoc])

/-- Every local correction coefficient is bounded by a constant depending
on the dimension times the harmonic weight of its total degree.
A quadratic or higher term thus has a square reciprocal saving. -/
public theorem squarefree_euler_correction_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ℝ} (hx : 0 ≤ x) (α : ι → ℝ) (v : ι → ℕ)
    (ha : ∀ i, 0 ≤ α i) (hb : ∀ i, α i ≤ 2 * x) :
    |squarefreeEulerCorrection x α v| ≤ (1 + 2 * (Fintype.card ι : ℝ)) * x ^ (∑ i, v i) := by
  have hbase : |∏ i, harmonicEulerInv x (v i)| ≤ ∏ i, x ^ v i := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ harmonic_euler_inv_abs_le hx _
  have hshift (i : ι) : |α i * ∏ j, if j = i
      then harmonicEulerInvShift x (v j) else harmonicEulerInv x (v j)| ≤ 2 * ∏ j, x ^ v j := by
    rw [abs_mul, abs_of_nonneg (ha i), Finset.abs_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl,
      ← Finset.mul_prod_erase _ (fun j ↦ x ^ v j) (Finset.mem_univ i),
      ← mul_assoc, ← mul_assoc]
    refine mul_le_mul (harmonic_euler_shift_abs_le hx (hb i) (v i))
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_)
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg (by norm_num only) (pow_nonneg hx _))
    exact (ite_eq_right (Finset.mem_erase.mp hj).1).symm ▸ harmonic_euler_inv_abs_le hx (v j)
  rw [squarefreeEulerCorrection]
  refine LE.le.trans_eq (b := (∏ i, x ^ v i) + ∑ _i : ι, 2 * ∏ j, x ^ v j) ?_ ?_
  · refine (abs_add_le _ _).trans (add_le_add hbase ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hshift i)
  · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.prod_pow_eq_pow_sum]
    ring

end PseudoPrime.AnalyticNumberTheory.AGP
