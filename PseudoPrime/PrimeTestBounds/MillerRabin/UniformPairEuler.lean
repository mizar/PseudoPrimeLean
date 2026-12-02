/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.NumberTheory.LSeries.Nonvanishing

public import Mathlib.Analysis.Complex.Basic
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianPairCharacterData
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Local Euler denominators for the three Jacobi pairs -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Three local signs determine the denominator of the unramified Euler factor. -/
public theorem pair_euler_denominator (a b c x : ℂ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) :
    (1 - x) * (1 - a * b * x) * (1 - a * c * x) * (1 - b * c * x) =
      if a = b ∧ b = c then (1 - x) ^ 4 else (1 - x ^ 2) ^ 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num only [and_self, true_and, false_and, and_false, ite_true, ite_false] <;>
    ring

/-- At a prime dividing one conductor factor, only the other pair remains. -/
public theorem pair_ramified_euler_denominator (b c x : ℂ) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) :
    (1 - x) * (1 - b * c * x) = if b = c then (1 - x) ^ 2 else 1 - x ^ 2 := by
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num only [ite_true, ite_false] <;>
    ring

/-- Coefficients of the local binomial expansion of `(1 - x)⁻ᵃ`,
defined by the ratio of successive coefficients. -/
public def eulerBinomial (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => eulerBinomial a k * ((a + k) / (k + 1))

/-- Exponents between zero and one give local coefficients between zero and one. -/
public theorem euler_binomial_mem {a : ℚ} (ha : a ∈ Set.Icc 0 1) (k : ℕ) :
    eulerBinomial a k ∈ Set.Icc 0 1 := by
  induction k with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ k
    ih =>
    have hd : 0 < (k : ℚ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos
    have hn := add_nonneg ha.1 (Nat.cast_nonneg (α := ℚ) k)
    have hr := (div_le_one hd).2 (by linarith only [ha.2] : a + k ≤ (k : ℚ) + 1)
    exact
      ⟨mul_nonneg ih.1 (div_nonneg hn hd.le),
        (mul_le_mul_of_nonneg_right ih.2 (div_nonneg hn hd.le)).trans
          (by simpa only [one_mul] using hr)⟩

/-- The split unramified factor has coefficient one at every degree. -/
public theorem euler_binomial_one (k : ℕ) : eulerBinomial 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k
    ih =>
    have hd : 0 < (k : ℚ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos
    rw [eulerBinomial, ih, one_mul, add_comm 1, div_self hd.ne']

/-- The even-degree expansion for a factor in the square of the local variable
retains the same coefficient bounds, with zero at odd degrees. -/
public theorem euler_even_binomial_mem {a : ℚ} (ha : a ∈ Set.Icc 0 1) (k : ℕ) :
    (if 2 ∣ k then eulerBinomial a (k / 2) else 0) ∈ Set.Icc 0 1 := by
  split
  · exact euler_binomial_mem ha _
  · exact ⟨le_rfl, zero_le_one⟩

/-- Assemble the local coefficients using the multiplicity of each prime factor. -/
public def pairEulerCoeff (localCoeff : ℕ → ℕ → ℚ) (n : ℕ) : ℚ :=
  ∏ p ∈ n.primeFactors, localCoeff p (n.factorization p)

/-- The product of local coefficients in the unit interval stays in that interval. -/
public theorem pair_euler_coeff_mem (localCoeff : ℕ → ℕ → ℚ) (n : ℕ)
    (h : ∀ p ∈ n.primeFactors, localCoeff p (n.factorization p) ∈ Set.Icc 0 1) :
    pairEulerCoeff localCoeff n ∈ Set.Icc 0 1 := by
  exact
    ⟨Finset.prod_nonneg (fun p hp ↦ (h p hp).1),
      Finset.prod_le_one₀ (fun p hp ↦ (h p hp).1) (fun p hp ↦ (h p hp).2)⟩

/-- All local coefficients equal to one on the support give global coefficient one. -/
public theorem pair_euler_coeff_eq_one (localCoeff : ℕ → ℕ → ℚ) (n : ℕ)
    (h : ∀ p ∈ n.primeFactors, localCoeff p (n.factorization p) = 1) :
    pairEulerCoeff localCoeff n = 1 := by exact Finset.prod_eq_one h

/-- Classify local factors by their denominator in the fourth power. -/
public inductive PairEulerKind
  | split
  | inert
  | ramifiedSplit
  | ramifiedInert

/-- Return the degree-`k` coefficient of the local fourth-root factor. -/
public def PairEulerKind.coeff : PairEulerKind → ℕ → ℚ
  | .split, _ => 1
  | .inert, k => if 2 ∣ k then eulerBinomial (1 / 2) (k / 2) else 0
  | .ramifiedSplit, k => eulerBinomial (1 / 2) k
  | .ramifiedInert, k => if 2 ∣ k then eulerBinomial (1 / 4) (k / 2) else 0

/-- Every coefficient assembled from the four local factor types lies in the unit interval. -/
public theorem pair_euler_global_mem (kind : ℕ → PairEulerKind) (n : ℕ) :
    pairEulerCoeff (fun p ↦ (kind p).coeff) n ∈ Set.Icc 0 1 := by
  apply pair_euler_coeff_mem
  intro p _
  cases kind p
  · exact ⟨zero_le_one, le_rfl⟩
  · exact euler_even_binomial_mem (by constructor <;> norm_num only) _
  · exact euler_binomial_mem (by constructor <;> norm_num only) _
  · exact euler_even_binomial_mem (by constructor <;> norm_num only) _

/-- If every prime factor is split, the assembled coefficient equals one. -/
public theorem pair_euler_global_eq_one (kind : ℕ → PairEulerKind) (n : ℕ)
    (h : ∀ p ∈ n.primeFactors, kind p = .split) :
    pairEulerCoeff (fun p ↦ (kind p).coeff) n = 1 := by
  apply pair_euler_coeff_eq_one
  intro p hp
  rw [h p hp]
  rfl

/-- Choose the local Euler factor from the three pair-character values.
With a vanishing pair value, a remaining value of one gives the split ramified factor. -/
public noncomputable def pairEulerKind (a b c : ℂ) : PairEulerKind := by
  classical
    exact
    if a = 1 ∧ b = 1 ∧ c = 1 then .split
    else
      if a = 0 ∨ b = 0 ∨ c = 0 then if a = 1 ∨ b = 1 ∨ c = 1 then .ramifiedSplit else .ramifiedInert
      else .inert

/-- Every integer at most the tested cutoff has Euler coefficient one when
all prime bases through that cutoff pass on a uniform Korselt triple. -/
public theorem pair_euler_coeff_of_pass {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {X : ℝ}
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    {m : ℕ} (hm : (m : ℝ) ≤ X) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    pairEulerCoeff (fun l ↦ (pairEulerKind (a l) (b l) (c l)).coeff) m = 1 := by
  intro a b c
  obtain ⟨_, _, _, _, _, _, hsmall⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  apply pair_euler_global_eq_one
  intro l hl
  have hprime := (Nat.mem_primeFactors.mp hl).1
  have hle : (l : ℝ) ≤ X := (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hl)).trans hm
  have h := hsmall l hprime hle
  exact ite_eq_left h

private theorem euler_binomial_eq_multichoose (a : ℚ) (k : ℕ) :
    eulerBinomial a k = Ring.multichoose a k := by
  induction k with
  | zero => rw [eulerBinomial, Ring.multichoose_zero_right]
  | succ k
    ih =>
    have hk : ((k : ℚ) + 1) ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos).ne'
    have hf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a (k + 1)
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, ←
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Nat.factorial_succ] at h
    simp only [Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_natCast, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_succ] at h
    rw [eulerBinomial, ih]
    field_simp [hk]
    apply mul_left_cancel₀ hf
    linear_combination -h

/-- The recursively defined local coefficients give the analytic expansion
of the inverse binomial factor throughout the open unit disk. -/
public theorem euler_binomial_has_series (a : ℚ) :
    HasFPowerSeriesOnBall (fun x : ℂ ↦ 1 / (1 - x) ^ (a : ℂ))
      (FormalMultilinearSeries.ofScalars ℂ (fun k ↦ (eulerBinomial a k : ℂ))) 0 1 := by
  have he (k : ℕ) : (eulerBinomial a k : ℂ) = Ring.choose ((a : ℂ) + k - 1) k := by
    rw [euler_binomial_eq_multichoose]
    exact (Ring.map_multichoose (Rat.castHom ℂ) a k).trans (Ring.multichoose_eq _ _)
  simp_rw [he]
  exact Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (a : ℂ)

/-- Coprime positive inputs have disjoint local factors, so their coefficients multiply. -/
public theorem pair_euler_coeff_mul (localCoeff : ℕ → ℕ → ℚ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m.Coprime n) :
    pairEulerCoeff localCoeff (m * n) =
      pairEulerCoeff localCoeff m * pairEulerCoeff localCoeff n := by
  unfold pairEulerCoeff
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have hnd : ¬p ∣ n := fun hd ↦
      (Finset.disjoint_left.mp h.disjoint_primeFactors) hp
        (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hd, hn⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd,
      add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    have hmd : ¬p ∣ m := fun hd ↦
      (Finset.disjoint_left.mp h.disjoint_primeFactors)
        (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hd, hm⟩) hp
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hmd,
      zero_add]

/-- The coefficient bound gives absolute Dirichlet convergence for `1 < Re s`. -/
public theorem pair_euler_series_summable (kind : ℕ → PairEulerKind) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
  intro n _
  have h := pair_euler_global_mem kind n
  rw [Complex.norm_ratCast, abs_of_nonneg (Rat.cast_nonneg.mpr h.1)]
  exact_mod_cast h.2

/-- At a prime power the assembled coefficient is exactly the local one. -/
public theorem pair_euler_coeff_prime_pow (kind : ℕ → PairEulerKind) {p : ℕ} (hp : p.Prime)
    (k : ℕ) : pairEulerCoeff (fun l ↦ (kind l).coeff) (p ^ k) = (kind p).coeff k := by
  by_cases hk : k = 0
  · subst k
    cases kind p <;>
      simp only [pow_zero, pairEulerCoeff, Nat.primeFactors_one, Finset.prod_empty,
        PairEulerKind.coeff, dvd_zero, ite_true, Nat.zero_div, eulerBinomial]
  · rw [pairEulerCoeff, Nat.primeFactors_prime_pow hk hp, Finset.prod_singleton,
      hp.factorization_pow, Finsupp.single_eq_same]

/-- In the absolute-convergence half-plane the assembled series is the product
of the local prime-power series in order of finite prime sets. -/
public theorem pair_euler_series_has_prod (kind : ℕ → PairEulerKind) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ ∑' k : ℕ, ((kind p.val).coeff k : ℂ) / (p.val : ℂ) ^ (k * s))
      (LSeries (fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)) s) := by
  let a := fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)
  have hm {m n : ℕ} (h : m.Coprime n) :
    LSeries.term a s (m * n) = LSeries.term a s m * LSeries.term a s n := by
    by_cases hm : m = 0
    · simp only [hm, zero_mul, LSeries.term_zero]
    by_cases hn : n = 0
    · simp only [hn, mul_zero, LSeries.term_zero]
    simp only [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
      LSeries.term_of_ne_zero hn, a, pair_euler_coeff_mul _ hm hn h, Rat.cast_mul, Nat.cast_mul,
      div_mul_div_comm]
    rw [← Complex.ofReal_natCast m, Complex.ofReal_mul_cpow (Nat.cast_nonneg m)]
  have h1 : LSeries.term a s 1 = 1 := by
    simp only [LSeries.term_of_ne_zero one_ne_zero, a, pairEulerCoeff, Nat.primeFactors_one,
      Finset.prod_empty, Rat.cast_one, Nat.cast_one, Complex.one_cpow, div_one]
  unfold LSeries
  convert
    EulerProduct.eulerProduct_hasProd h1 (fun h ↦ hm h) (pair_euler_series_summable kind hs).norm
      (LSeries.term_zero a s) using
    1
  funext p
  apply tsum_congr
  intro k
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.property.ne_zero)]
  dsimp only [a]
  rw [pair_euler_coeff_prime_pow kind p.property, Nat.cast_pow, ←
    Complex.cpow_nat_mul'
      (by simp only [Complex.natCast_arg, mul_zero, neg_lt_zero.mpr Real.pi_pos])
      (by simp only [Complex.natCast_arg, mul_zero, Real.pi_pos.le])]

/-- The value of the Dirichlet series equals its convergent Euler product. -/
public theorem pair_euler_series_tprod (kind : ℕ → PairEulerKind) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)) s =
      ∏' p : Nat.Primes, ∑' k : ℕ, ((kind p.val).coeff k : ℂ) / (p.val : ℂ) ^ (k * s) :=
  (pair_euler_series_has_prod kind hs).tprod_eq.symm

/-- Inside the unit disk the local coefficient series sums to the inverse binomial factor. -/
public theorem euler_binomial_has_sum (a : ℚ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ ↦ (eulerBinomial a k : ℂ) * x ^ k) (1 / (1 - x) ^ (a : ℂ)) := by
  have hx' : x ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hx
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, sub_zero] using
    (euler_binomial_has_series a).hasSum_sub hx'

/-- Evaluating only the even degrees gives the inverse binomial factor in `x²`. -/
public theorem euler_even_binomial_has_sum (a : ℚ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ ↦ ((if 2 ∣ k then eulerBinomial a (k / 2) else 0 : ℚ) : ℂ) * x ^ k)
      (1 / (1 - x ^ 2) ^ (a : ℂ)) := by
  have hx₂ : ‖x ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx (by decide)
  have he := euler_binomial_has_sum a hx₂
  refine (add_zero (1 / (1 - x ^ 2) ^ (a : ℂ))).symm ▸ HasSum.even_add_odd ?_ ?_
  · convert he using 1
    funext k
    rw [ite_eq_left (dvd_mul_right 2 k), Nat.mul_div_cancel_left k (by decide), pow_mul]
  · convert (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0) using 1
    funext k
    have hn : ¬2 ∣ 2 * k + 1 := fun h ↦ Nat.not_even_two_mul_add_one k (even_iff_two_dvd.mpr h)
    rw [ite_eq_right hn, Rat.cast_zero, zero_mul]

/-- The fourth power of each local series is the reciprocal of its Euler denominator. -/
public theorem pair_euler_local_fourth (kind : PairEulerKind) {x : ℂ} (hx : ‖x‖ < 1) :
    (∑' k : ℕ, (kind.coeff k : ℂ) * x ^ k) ^ 4 =
      match kind with
      | .split => 1 / (1 - x) ^ 4
      | .inert => 1 / (1 - x ^ 2) ^ 2
      | .ramifiedSplit => 1 / (1 - x) ^ 2
      | .ramifiedInert => 1 / (1 - x ^ 2) := by
  have h (a : ℚ) (y : ℂ) : (1 / y ^ (a : ℂ)) ^ (4 : ℕ) = 1 / y ^ ((a : ℂ) * (4 : ℕ)) := by
    rw [div_pow, one_pow, Complex.cpow_mul_nat]
  cases kind
  · have he := (euler_binomial_has_sum 1 hx).tsum_eq
    simp only [euler_binomial_one, Rat.cast_one, one_mul, Complex.cpow_one] at he
    simp only [PairEulerKind.coeff, Rat.cast_one, one_mul, he, div_pow, one_pow]
  · rw [show (∑' k : ℕ, (PairEulerKind.inert.coeff k : ℂ) * x ^ k) = _ from
        (euler_even_binomial_has_sum (1 / 2) hx).tsum_eq,
      h]
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Nat.cast_ofNat, Complex.cpow_two]
  · rw [show (∑' k : ℕ, (PairEulerKind.ramifiedSplit.coeff k : ℂ) * x ^ k) = _ from
        (euler_binomial_has_sum (1 / 2) hx).tsum_eq,
      h]
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Nat.cast_ofNat, Complex.cpow_two]
  · rw [show (∑' k : ℕ, (PairEulerKind.ramifiedInert.coeff k : ℂ) * x ^ k) = _ from
        (euler_even_binomial_has_sum (1 / 4) hx).tsum_eq,
      h]
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Nat.cast_ofNat, Complex.cpow_one]

/-- At unramified primes the fourth power recovers the four original Euler factors. -/
public theorem pair_euler_unramified_fourth (a b c : ℂ) {x : ℂ} (hx : ‖x‖ < 1) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    (∑' k : ℕ, ((pairEulerKind (a * b) (a * c) (b * c)).coeff k : ℂ) * x ^ k) ^ 4 =
      1 / ((1 - x) * (1 - a * b * x) * (1 - a * c * x) * (1 - b * c * x)) := by
  rw [pair_euler_local_fourth _ hx, pair_euler_denominator a b c x ha hb hc]
  unfold pairEulerKind
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num only [and_self, true_and, false_and, and_false, true_or, false_or, or_false, ite_true,
      ite_false]

/-- When the first two pair values vanish, the fourth power retains the zeta
factor and the factor of the surviving pair. -/
public theorem pair_euler_ramified_fourth (b c : ℂ) {x : ℂ} (hx : ‖x‖ < 1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) :
    (∑' k : ℕ, ((pairEulerKind 0 0 (b * c)).coeff k : ℂ) * x ^ k) ^ 4 =
      1 / ((1 - x) * (1 - b * c * x)) := by
  rw [pair_euler_local_fourth _ hx, pair_ramified_euler_denominator b c x hb hc]
  unfold pairEulerKind
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num only [and_self, true_and, false_and, and_false, true_or, false_or, or_false, ite_true,
      ite_false]

/-- A local fourth-power identity at every prime lifts to the product of
zeta and the three Dirichlet L-series in the absolute-convergence half-plane. -/
public theorem pair_euler_series_fourth_of_local (kind : ℕ → PairEulerKind) {u v w : ℕ}
    (a : DirichletCharacter ℂ u) (b : DirichletCharacter ℂ v) (c : DirichletCharacter ℂ w) {s : ℂ}
    (hs : 1 < s.re)
    (hlocal :
      ∀ p : Nat.Primes,
        (∑' k : ℕ, ((kind p.val).coeff k : ℂ) / (p.val : ℂ) ^ (k * s)) ^ 4 =
          (1 - (p.val : ℂ) ^ (-s))⁻¹ * (1 - a p.val * (p.val : ℂ) ^ (-s))⁻¹ *
            (1 - b p.val * (p.val : ℂ) ^ (-s))⁻¹ *
            (1 - c p.val * (p.val : ℂ) ^ (-s))⁻¹) :
    (LSeries (fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)) s) ^ 4 =
      riemannZeta s * LSeries (fun n ↦ a n) s * LSeries (fun n ↦ b n) s *
        LSeries (fun n ↦ c n) s := by
  have hp := (pair_euler_series_has_prod kind hs).pow 4
  have hz :=
    (((riemannZeta_eulerProduct_hasProd hs).mul (a.LSeries_eulerProduct_hasProd hs)).mul
          (b.LSeries_eulerProduct_hasProd hs)).mul
      (c.LSeries_eulerProduct_hasProd hs)
  exact hp.unique (by simpa only [hlocal] using hz)

/-- If at most one of the three local symbols vanishes, the local series
recovers all the original Euler factors after taking its fourth power. -/
public theorem pair_euler_fourth_of_signs (a b c : ℂ) {x : ℂ} (hx : ‖x‖ < 1)
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1) (hc : c = 0 ∨ c = 1 ∨ c = -1)
    (hab : a ≠ 0 ∨ b ≠ 0) (hac : a ≠ 0 ∨ c ≠ 0) (hbc : b ≠ 0 ∨ c ≠ 0) :
    (∑' k : ℕ, ((pairEulerKind (a * b) (a * c) (b * c)).coeff k : ℂ) * x ^ k) ^ 4 =
      1 / ((1 - x) * (1 - a * b * x) * (1 - a * c * x) * (1 - b * c * x)) := by
  rw [pair_euler_local_fourth _ hx]
  unfold pairEulerKind
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    norm_num only [not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true,
      and_self, true_and, false_and, and_false, ite_true, ite_false, zero_mul, mul_zero, sub_zero,
      mul_one, one_mul] at * <;>
    apply congrArg (fun z : ℂ ↦ 1 / z) <;>
    ring

/-- Pair-character values at natural inputs multiply the two Jacobi values. -/
public theorem pair_jacobi_value_mul {p q : ℕ} [NeZero p] [NeZero q] (hp : Odd p) (hq : Odd q)
    (l : ℕ) :
    NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq) l =
      NumberTheory.complexJacobiNumeratorCharacter p hp l *
        NumberTheory.complexJacobiNumeratorCharacter q hq l := by
  have he (n : ℕ) [NeZero n] (hn : Odd n) :
    NumberTheory.complexJacobiNumeratorCharacter n hn l = (jacobiSym (l : ℤ) n : ℂ) := by
    simpa only [Int.cast_natCast] using
      NumberTheory.complexJacobiNumeratorCharacter_apply_int n hn (l : ℤ)
  rw [he, he, he, jacobiSym.mul_right, Int.cast_mul]

private theorem local_jacobi_sign {p l : ℕ} [NeZero p] (hp : Odd p) :
    let z := NumberTheory.complexJacobiNumeratorCharacter p hp l
    (z = 0 ∨ z = 1 ∨ z = -1) ∧ (z = 0 ↔ ¬l.Coprime p) := by
  have he : NumberTheory.complexJacobiNumeratorCharacter p hp l = (jacobiSym (l : ℤ) p : ℂ) := by
    simpa only [Int.cast_natCast] using
      NumberTheory.complexJacobiNumeratorCharacter_apply_int p hp (l : ℤ)
  have hz : (jacobiSym (l : ℤ) p : ℂ) = 0 ↔ ¬l.Coprime p := by
    rw [Int.cast_eq_zero, jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast,
      Nat.coprime_iff_gcd_eq_one]
  dsimp only
  rw [he]
  refine ⟨?_, hz⟩
  by_cases h : l.Coprime p
  · have hs :=
      jacobiSym.eq_one_or_neg_one
        (show (l : ℤ).gcd p = 1 by
          rw [Int.gcd_natCast_natCast]; exact h.gcd_eq_one)
    exact
      Or.inr
        (hs.imp (fun h ↦ by rw [h, Int.cast_one]) (fun h ↦ by rw [h, Int.cast_neg, Int.cast_one]))
  · exact Or.inl (hz.mpr h)

/-- For distinct odd primes the assembled Dirichlet series has fourth power
`ζ` times the three pair-character L-series throughout the half-plane `1 < Re s`. -/
public theorem pair_jacobi_series_fourth {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hop : Odd p)
    (hoq : Odd q) (hor : Odd r) {s : ℂ} (hs : 1 < s.re) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor)
    (LSeries (fun n ↦ (pairEulerCoeff (fun l ↦ (pairEulerKind (a l) (b l) (c l)).coeff) n : ℂ)) s) ^
        4 =
      riemannZeta s * LSeries (fun n ↦ a n) s * LSeries (fun n ↦ b n) s *
        LSeries (fun n ↦ c n) s := by
  intro a b c
  apply pair_euler_series_fourth_of_local _ a b c hs
  intro l
  let x := (l.val : ℂ) ^ (-s)
  have hx : ‖x‖ < 1 := by
    dsimp only [x]
    rw [Complex.norm_natCast_cpow_of_pos l.property.pos, Complex.neg_re]
    exact
      Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr l.property.one_lt)
        (neg_lt_zero.mpr (zero_lt_one.trans hs))
  have hpair {u v : ℕ} [NeZero u] [NeZero v] (hu : u.Prime) (hv : v.Prime) (hou : Odd u)
    (hov : Odd v) (hne : u ≠ v) :
    NumberTheory.complexJacobiNumeratorCharacter u hou l.val ≠ 0 ∨
      NumberTheory.complexJacobiNumeratorCharacter v hov l.val ≠ 0 := by
    by_cases hlu : l.val = u
    · right
      exact fun h ↦
        (local_jacobi_sign hov).2.mp h (Nat.coprime_primes l.property hv |>.2 (hlu.trans_ne hne))
    · left
      exact fun h ↦ (local_jacobi_sign hou).2.mp h (Nat.coprime_primes l.property hu |>.2 hlu)
  dsimp only [a, b, c]
  rw [pair_jacobi_value_mul hop hoq, pair_jacobi_value_mul hop hor, pair_jacobi_value_mul hoq hor]
  have hpow (k : ℕ) : ((l.val : ℂ) ^ (k * s))⁻¹ = x ^ k := by
    rw [Complex.cpow_nat_mul, ← inv_pow, ← Complex.cpow_neg]
  simp only [div_eq_mul_inv, hpow]
  exact
    (pair_euler_fourth_of_signs _ _ _ hx (local_jacobi_sign hop).1 (local_jacobi_sign hoq).1
          (local_jacobi_sign hor).1 (hpair hp hq hop hoq hpq) (hpair hp hr hop hor hpr)
          (hpair hq hr hoq hor hqr)).trans
      (by simp only [x, one_div, mul_inv_rev, mul_comm, mul_assoc])

/-- The fourth-root Dirichlet series is nonvanishing in `Re s > 1`, since
zeta and all three Jacobi pair series are nonvanishing there. -/
public theorem pair_jacobi_series_ne_zero {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hop : Odd p) (hoq : Odd q) (hor : Odd r) {s : ℂ} (hs : 1 < s.re) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor)
    (LSeries (fun n ↦ (pairEulerCoeff (fun l ↦ (pairEulerKind (a l) (b l) (c l)).coeff) n : ℂ)) s) ≠
      0 := by
  intro a b c hzero
  have hid := pair_jacobi_series_fourth hp hq hr hpq hpr hqr hop hoq hor hs
  dsimp only at hid
  rw [hzero, zero_pow (by decide : (4 : ℕ) ≠ 0)] at hid
  exact
    (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hs) (a.LSeries_ne_zero_of_one_lt_re hs))
          (b.LSeries_ne_zero_of_one_lt_re hs))
        (c.LSeries_ne_zero_of_one_lt_re hs))
      hid.symm

/-- The bounded local coefficients give a holomorphic Dirichlet series on
the open half-plane `Re s > 1`, with no additional hypotheses on the factor types. -/
public theorem pair_euler_series_analytic (kind : ℕ → PairEulerKind) :
    AnalyticOnNhd ℂ (LSeries (fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)))
      {s : ℂ | 1 < s.re} := by
  let a := fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)
  have hb : LSeries.abscissaOfAbsConv a ≤ 1 := by
    apply LSeries.abscissaOfAbsConv_le_of_le_const
    refine ⟨1, fun n _ ↦ ?_⟩
    have h := pair_euler_global_mem kind n
    dsimp only [a]
    rw [Complex.norm_ratCast, abs_of_nonneg (Rat.cast_nonneg.mpr h.1)]
    exact_mod_cast h.2
  intro s hs
  have h : (1 : ℝ) < s.re := hs
  exact LSeries_analyticOnNhd a s (hb.trans_lt (by exact_mod_cast h))

/-- An analytic nonvanishing product admits a fourth root analytic at the
center, with any specified fourth-root value there. The normalized ratio
equals one at the center and thus lies locally in the principal slit plane. -/
public theorem analytic_fourth_root_near {g : ℂ → ℂ} {s w : ℂ} (hg : AnalyticAt ℂ g s)
    (h₀ : g s ≠ 0) (hw : w ^ 4 = g s) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f s ∧ f s = w ∧ ∀ z, f z ^ 4 = g z := by
  let f := fun z ↦ w * (g z / g s) ^ (1 / 4 : ℂ)
  have hn : g s / g s = 1 := div_self h₀
  have ha : AnalyticAt ℂ (fun z ↦ g z / g s) s := hg.div analyticAt_const h₀
  have hm : g s / g s ∈ Complex.slitPlane := hn ▸ Complex.one_mem_slitPlane
  refine ⟨f, analyticAt_const.mul (ha.cpow analyticAt_const hm), ?_, ?_⟩
  · simp only [f, hn, Complex.one_cpow, mul_one]
  · intro z
    dsimp only [f]
    rw [mul_pow, hw, ← Complex.cpow_mul_nat]
    norm_num only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num only : (4 : ℂ) ≠ 0),
      Complex.cpow_one]
    rw [← mul_div_assoc, mul_comm (g s), mul_div_cancel_right₀ _ h₀]

/-- Along any filter, two fourth roots with a common nonzero limit agree
eventually if their fourth powers agree eventually. -/
public theorem fourth_roots_eq_of_tendsto {ι : Type*} {l : Filter ι} {f g : ι → ℂ} {w : ℂ}
    (hf : Filter.Tendsto f l (nhds w)) (hg : Filter.Tendsto g l (nhds w)) (hn : w ≠ 0)
    (hp : Filter.Eventually (fun z ↦ f z ^ 4 = g z ^ 4) l) :
    Filter.Eventually (fun z ↦ f z = g z) l := by
  have h₁ : w + w ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero (by norm_num only) hn
  have h₂ : w ^ 2 + w ^ 2 ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero (by norm_num only) (pow_ne_zero _ hn)
  have h₁' := (hf.add hg).eventually (isOpen_ne.mem_nhds h₁)
  have h₂' := ((hf.pow 2).add (hg.pow 2)).eventually (isOpen_ne.mem_nhds h₂)
  filter_upwards [hp, h₁', h₂'] with z hz hz₁ hz₂
  have h : (f z - g z) * (f z + g z) * (f z ^ 2 + g z ^ 2) = 0 := by linear_combination hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hz₂)).resolve_right hz₁)

/-- Continuous fourth roots with the same nonzero value at the center agree
locally whenever their fourth powers agree locally. -/
public theorem fourth_root_eventually_eq {f g : ℂ → ℂ} {s : ℂ} (hf : ContinuousAt f s)
    (hg : ContinuousAt g s) (he : f s = g s) (hn : f s ≠ 0)
    (hp : Filter.Eventually (fun z ↦ f z ^ 4 = g z ^ 4) (nhds s)) :
    Filter.Eventually (fun z ↦ f z = g z) (nhds s) :=
  fourth_roots_eq_of_tendsto hf.tendsto (he.symm ▸ hg.tendsto) hn hp

private theorem regularized_zeta_analytic_at_one :
    AnalyticAt ℂ (Function.update (fun s : ℂ ↦ (s - 1) * riemannZeta s) 1 1) 1 := by
  let f := fun s : ℂ ↦ (s - 1) * riemannZeta s
  have hlim : Filter.Tendsto f (nhdsWithin 1 ({1}ᶜ : Set ℂ)) (nhds 1) := riemannZeta_residue_one
  have hbounded : {s : ℂ | ‖f s‖ < 2} ∈ nhdsWithin 1 ({1}ᶜ : Set ℂ) :=
    hlim.norm.eventually (gt_mem_nhds (by norm_num only [norm_one]))
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hbounded
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hd : DifferentiableOn ℂ f (Metric.ball 1 r \ {1}) := by
    intro s hs
    have hn : s ≠ 1 := hs.2
    exact
      ((differentiableAt_id.sub (differentiableAt_const _)).mul
          (analyticOn_riemannZeta s hn).differentiableAt).differentiableWithinAt
  have hb : BddAbove (norm ∘ f '' (Metric.ball 1 r \ {1})) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact le_of_lt (hsub ⟨hball hs.1, hs.2⟩)
  have h := Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 1 hr) hd hb
  rw [hlim.limUnder_eq] at h
  exact h.analyticOnNhd Metric.isOpen_ball 1 (Metric.mem_ball_self hr)

/-- Removing the zeta pole at one gives a product with a nonzero analytic
fourth root near one for three nonprincipal characters. -/
public theorem pair_regularized_product_root {u v w : ℕ} [NeZero u] [NeZero v] [NeZero w]
    (a : DirichletCharacter ℂ u) (b : DirichletCharacter ℂ v) (c : DirichletCharacter ℂ w)
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) :
    ∃ H : ℂ → ℂ,
      AnalyticAt ℂ H 1 ∧
        H 1 ≠ 0 ∧
        ∀ s ≠ 1,
          H s ^ 4 = (s - 1) * riemannZeta s * a.LFunction s * b.LFunction s * c.LFunction s := by
  let g := fun s : ℂ ↦
    Function.update (fun z : ℂ ↦ (z - 1) * riemannZeta z) 1 1 s * a.LFunction s * b.LFunction s *
      c.LFunction s
  have hg : AnalyticAt ℂ g 1 := by
    exact
      ((regularized_zeta_analytic_at_one.mul
                ((DirichletCharacter.differentiable_LFunction ha).analyticAt 1)).mul
            ((DirichletCharacter.differentiable_LFunction hb).analyticAt 1)).mul
        ((DirichletCharacter.differentiable_LFunction hc).analyticAt 1)
  have hn : g 1 ≠ 0 := by
    simp only [g, Function.update_self, one_mul]
    exact
      mul_ne_zero
        (mul_ne_zero
          (a.LFunction_ne_zero_of_one_le_re (.inl ha) (by norm_num only [Complex.one_re]))
          (b.LFunction_ne_zero_of_one_le_re (.inl hb) (by norm_num only [Complex.one_re])))
        (c.LFunction_ne_zero_of_one_le_re (.inl hc) (by norm_num only [Complex.one_re]))
  have hw : ((g 1) ^ (1 / 4 : ℂ)) ^ (4 : ℕ) = g 1 := by
    rw [← Complex.cpow_mul_nat]
    norm_num only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num only : (4 : ℂ) ≠ 0),
      Complex.cpow_one]
  obtain ⟨H, hH, _, he⟩ := analytic_fourth_root_near hg hn hw
  refine ⟨H, hH, ?_, fun s hs ↦ ?_⟩
  · intro h
    have he₁ := he 1
    rw [h, zero_pow (by decide : (4 : ℕ) ≠ 0)] at he₁
    exact hn he₁.symm
  · simpa only [g, Function.update_of_ne hs] using he s

private theorem norm_fourth_eq_sqrt_sqrt (z : ℂ) : ‖z‖ = Real.sqrt (Real.sqrt ‖z ^ (4 : ℕ)‖) := by
  rw [norm_pow, show ‖z‖ ^ (4 : ℕ) = (‖z‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

/-- After multiplication by the quarter power of `s - 1`, the norm of the
Jacobi Dirichlet series tends to a positive limit from `Re s > 1`. -/
public theorem pair_jacobi_scaled_norm_limit {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hop : Odd p) (hoq : Odd q) (hor : Odd r)
    (ha : NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq) ≠ 1)
    (hb : NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor) ≠ 1)
    (hc : NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor) ≠ 1) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor)
    let F := fun s : ℂ ↦
      LSeries (fun n ↦ (pairEulerCoeff (fun l ↦ (pairEulerKind (a l) (b l) (c l)).coeff) n : ℂ)) s
    ∃ M > 0,
      Filter.Tendsto (fun s : ℂ ↦ ‖(s - 1) ^ (1 / 4 : ℂ) * F s‖) (nhdsWithin 1 {s : ℂ | 1 < s.re})
        (nhds M) := by
  intro a b c F
  obtain ⟨H, han, hn, he⟩ := pair_regularized_product_root a b c ha hb hc
  refine ⟨‖H 1‖, norm_pos_iff.mpr hn, ?_⟩
  apply (han.continuousAt.norm.continuousWithinAt).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1 < s.re := hs
  have hs₁ : s ≠ 1 := fun h ↦ by
    rw [h, Complex.one_re] at hs'; exact (lt_irrefl _ hs')
  have hF := pair_jacobi_series_fourth hp hq hr hpq hpr hqr hop hoq hor hs'
  change F s ^ 4 = _ at hF
  have he' := he s hs₁
  rw [a.LFunction_eq_LSeries hs', b.LFunction_eq_LSeries hs', c.LFunction_eq_LSeries hs'] at he'
  have hh : ((s - 1) ^ (1 / 4 : ℂ) * F s) ^ (4 : ℕ) = H s ^ 4 := by
    rw [mul_pow, ← Complex.cpow_mul_nat, hF, he']
    norm_num only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num only : (4 : ℂ) ≠ 0),
      Complex.cpow_one]
    ring
  rw [norm_fourth_eq_sqrt_sqrt (H s), norm_fourth_eq_sqrt_sqrt ((s - 1) ^ (1 / 4 : ℂ) * F s), hh]

/-- At real arguments greater than one the series takes nonnegative real values,
since every prime-product coefficient and every real power weight is nonnegative. -/
public theorem pair_euler_series_real_nonneg (kind : ℕ → PairEulerKind) {σ : ℝ} (hσ : 1 < σ) :
    let F := LSeries (fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)) (σ : ℂ)
    F.im = 0 ∧ 0 ≤ F.re := by
  let a := fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)
  have hs := pair_euler_series_summable kind (s := (σ : ℂ)) (Complex.ofReal_re σ ▸ hσ)
  have ht (n : ℕ) : ∃ u : ℝ, 0 ≤ u ∧ LSeries.term a (σ : ℂ) n = (u : ℂ) := by
    by_cases hn : n = 0
    · exact ⟨0, le_rfl, by rw [hn, LSeries.term_zero, Complex.ofReal_zero]⟩
    let b : ℚ := pairEulerCoeff (fun p ↦ (kind p).coeff) n
    refine
      ⟨(b : ℝ) / (n : ℝ) ^ σ,
        div_nonneg (Rat.cast_nonneg.mpr (pair_euler_global_mem kind n).1)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ?_⟩
    rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n),
      Complex.ofReal_natCast, Complex.ofReal_ratCast]
  change (∑' n, LSeries.term a (σ : ℂ) n).im = 0 ∧ 0 ≤ (∑' n, LSeries.term a (σ : ℂ) n).re
  rw [Complex.im_tsum hs, Complex.re_tsum hs]
  constructor
  · calc
      _ = ∑' _ : ℕ, (0 : ℝ) :=
        tsum_congr fun n ↦ by
          obtain ⟨u, _, hu⟩ := ht n
          rw [hu, Complex.ofReal_im]
      _ = 0 := tsum_zero
  · apply tsum_nonneg
    intro n
    obtain ⟨u, hun, hu⟩ := ht n
    rw [hu, Complex.ofReal_re]
    exact hun

/-- On the real axis above one, the normalized series itself converges to
the positive fourth-root value, by nonnegativity of its coefficients. -/
public theorem pair_jacobi_scaled_real_limit {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hop : Odd p) (hoq : Odd q) (hor : Odd r)
    (ha : NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq) ≠ 1)
    (hb : NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor) ≠ 1)
    (hc : NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor) ≠ 1) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor)
    let F := fun s : ℂ ↦
      LSeries (fun n ↦ (pairEulerCoeff (fun l ↦ (pairEulerKind (a l) (b l) (c l)).coeff) n : ℂ)) s
    ∃ M : ℝ,
      0 < M ∧
        Filter.Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) ^ (1 / 4 : ℂ) * F (σ : ℂ))
          (nhdsWithin 1 (Set.Ioi 1)) (nhds (M : ℂ)) := by
  intro a b c F
  obtain ⟨M, hM, ht⟩ := pair_jacobi_scaled_norm_limit hp hq hr hpq hpr hqr hop hoq hor ha hb hc
  have hcast :
    Filter.Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
      (nhdsWithin 1 {s : ℂ | 1 < s.re}) := by
    apply Filter.tendsto_inf.2
    refine ⟨?_, Filter.tendsto_principal.2 ?_⟩
    · have ht' :=
        (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).continuousWithinAt (s := Set.Ioi 1)
      exact Complex.ofReal_one ▸ ht'.tendsto
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using (show 1 < σ from hσ)
  refine ⟨M, hM, ?_⟩
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (ht.comp hcast)).congr'
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : 1 < σ := hσ
  have ⟨hi, hr⟩ := pair_euler_series_real_nonneg (fun l ↦ pairEulerKind (a l) (b l) (c l)) hσ'
  have hF : ((F (σ : ℂ)).re : ℂ) = F (σ : ℂ) := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · exact (Complex.ofReal_im _).trans hi.symm
  have hpow : ((σ : ℂ) - 1) ^ (1 / 4 : ℂ) = ((((σ - 1 : ℝ) ^ (1 / 4 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (sub_nonneg.mpr hσ'.le)]
    norm_num only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  change (‖((σ : ℂ) - 1) ^ (1 / 4 : ℂ) * F (σ : ℂ)‖ : ℂ) = _
  rw [hpow, ← hF, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hσ'.le) _) hr)]

/-- The regularized Jacobi series on the real axis above one agrees near
one with a nonvanishing branch analytic at one. -/
public theorem pair_jacobi_matches_real_branch {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hop : Odd p) (hoq : Odd q) (hor : Odd r)
    (ha : NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq) ≠ 1)
    (hb : NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor) ≠ 1)
    (hc : NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor) ≠ 1) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor)
    let F := fun s : ℂ ↦
      LSeries (fun n ↦ (pairEulerCoeff (fun l ↦ (pairEulerKind (a l) (b l) (c l)).coeff) n : ℂ)) s
    ∃ H : ℂ → ℂ,
      AnalyticAt ℂ H 1 ∧
        H 1 ≠ 0 ∧
        Filter.Eventually (fun σ : ℝ ↦ H (σ : ℂ) = ((σ : ℂ) - 1) ^ (1 / 4 : ℂ) * F (σ : ℂ))
          (nhdsWithin 1 (Set.Ioi 1)) := by
  intro a b c F
  obtain ⟨M, hM, ht⟩ := pair_jacobi_scaled_real_limit hp hq hr hpq hpr hqr hop hoq hor ha hb hc
  obtain ⟨H, han, hn, he⟩ := pair_regularized_product_root a b c ha hb hc
  let G := fun σ : ℝ ↦ ((σ : ℂ) - 1) ^ (1 / 4 : ℂ) * F (σ : ℂ)
  have hcast : Filter.Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    have ht' :=
      (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).continuousWithinAt (s := Set.Ioi 1)
    exact Complex.ofReal_one ▸ ht'.tendsto
  have hpow :
    Filter.Eventually (fun σ : ℝ ↦ G σ ^ 4 = H (σ : ℂ) ^ 4) (nhdsWithin 1 (Set.Ioi 1)) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ' : 1 < σ := hσ
    have hs : 1 < (σ : ℂ).re := Complex.ofReal_re σ ▸ hσ'
    have hne : (σ : ℂ) ≠ 1 := fun h ↦ by
      rw [h, Complex.one_re] at hs; exact (lt_irrefl _ hs)
    have hF := pair_jacobi_series_fourth hp hq hr hpq hpr hqr hop hoq hor hs
    change F (σ : ℂ) ^ 4 = _ at hF
    have he' := he (σ : ℂ) hne
    rw [a.LFunction_eq_LSeries hs, b.LFunction_eq_LSeries hs, c.LFunction_eq_LSeries hs] at he'
    dsimp only [G]
    rw [mul_pow, ← Complex.cpow_mul_nat, hF, he']
    norm_num only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num only : (4 : ℂ) ≠ 0),
      Complex.cpow_one]
    ring
  have hlim := han.continuousAt.tendsto.comp hcast
  have hval : (M : ℂ) ^ (4 : ℕ) = H 1 ^ 4 :=
    tendsto_nhds_unique (ht.pow 4) ((hlim.pow 4).congr' (hpow.mono fun _ h ↦ h.symm))
  let k : ℂ := (M : ℂ) / H 1
  have hk : k * H 1 = (M : ℂ) := div_mul_cancel₀ _ hn
  have hk4 : k ^ 4 = 1 := by
    rw [show k = (M : ℂ) / H 1 from rfl, div_pow, hval, div_self (pow_ne_zero _ hn)]
  refine ⟨fun s ↦ k * H s, analyticAt_const.mul han, ?_, ?_⟩
  · change k * H 1 ≠ 0
    rw [hk]
    exact Complex.ofReal_ne_zero.mpr hM.ne'
  have hlim' := Filter.Tendsto.mul (tendsto_const_nhds (x := k)) hlim
  rw [hk] at hlim'
  apply fourth_roots_eq_of_tendsto hlim' ht (Complex.ofReal_ne_zero.mpr hM.ne')
  filter_upwards [hpow] with σ hσ
  change (k * H (σ : ℂ)) ^ 4 = G σ ^ 4
  rw [mul_pow, hk4, one_mul, hσ]

private theorem analytic_eq_on_right_half_ball {F H : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {s : ℂ | 1 < s.re}) (hH : AnalyticAt ℂ H 1)
    (he : Filter.Eventually (fun σ : ℝ ↦ F (σ : ℂ) = H (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1))) :
    Filter.Eventually (fun s ↦ F s = H s) (nhdsWithin 1 {s : ℂ | 1 < s.re}) := by
  obtain ⟨r, hr, hrH⟩ := Metric.mem_nhds_iff.mp hH.eventually_analyticAt
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.mp hU
  let e := min r d / 2
  have hepos : 0 < e := half_pos (lt_min hr hd)
  have her : e < r := (half_lt_self (lt_min hr hd)).trans_le (min_le_left _ _)
  have hed : e < d := (half_lt_self (lt_min hr hd)).trans_le (min_le_right _ _)
  let t : ℝ := 1 + e
  have ht : 1 < t := lt_add_of_pos_right _ hepos
  have htr : (t : ℂ) ∈ Metric.ball (1 : ℂ) r := by
    rw [Metric.mem_ball, ← Complex.ofReal_one, Complex.isometry_ofReal.dist_eq]
    rw [Real.dist_eq,
      show t - 1 = e by
        dsimp only [t]; ring,
      abs_of_pos hepos]
    exact her
  let V := Metric.ball (1 : ℂ) r ∩ {s : ℂ | 1 < s.re}
  have hV : Convex ℝ V :=
    (convex_ball _ _).inter (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 1)
  have htV : (t : ℂ) ∈ V := ⟨htr, Complex.ofReal_re t ▸ ht⟩
  have hmatch : Filter.Frequently (fun z : ℂ ↦ F z = H z) (nhdsWithin (t : ℂ) ({(t : ℂ)}ᶜ)) := by
    have hc :
      Filter.Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (nhdsWithin t ({t}ᶜ))
        (nhdsWithin (t : ℂ) ({(t : ℂ)}ᶜ)) := by
      apply Filter.tendsto_inf.2
      refine ⟨Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto, ?_⟩
      apply Filter.tendsto_principal.2
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact fun h ↦ hσ (Complex.ofReal_injective h)
    apply hc.frequently
    apply Filter.Eventually.frequently
    have htball : t ∈ Metric.ball (1 : ℝ) d := by
      rw [Metric.mem_ball, Real.dist_eq,
        show t - 1 = e by
          dsimp only [t]; ring,
        abs_of_pos hepos]
      exact hed
    have hN :=
      nhdsWithin_le_nhds (s := ({t}ᶜ : Set ℝ))
        ((Metric.isOpen_ball.inter isOpen_Ioi).mem_nhds ⟨htball, Set.mem_Ioi.mpr ht⟩)
    filter_upwards [hN] with σ hσ
    exact hsub ⟨hdU hσ.1, hσ.2⟩
  have hEq :=
    (hF.mono Set.inter_subset_right).eqOn_of_preconnected_of_frequently_eq (fun _ hz ↦ hrH hz.1)
      hV.isPreconnected htV hmatch
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 hr), self_mem_nhdsWithin] with z hz hz'
  exact hEq ⟨hz, hz'⟩

/-- The normalized Jacobi Euler series extends analytically to one, with a
nonzero value there. The identity theorem extends the real-axis match. -/
public theorem pair_jacobi_matches_branch {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hop : Odd p) (hoq : Odd q) (hor : Odd r)
    (ha : NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq) ≠ 1)
    (hb : NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor) ≠ 1)
    (hc : NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor) ≠ 1) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor)
    let F := fun s : ℂ ↦
      LSeries (fun n ↦ (pairEulerCoeff (fun l ↦ (pairEulerKind (a l) (b l) (c l)).coeff) n : ℂ)) s
    ∃ H : ℂ → ℂ,
      AnalyticAt ℂ H 1 ∧
        H 1 ≠ 0 ∧
        Filter.Eventually (fun s : ℂ ↦ H s = (s - 1) ^ (1 / 4 : ℂ) * F s)
          (nhdsWithin 1 {s : ℂ | 1 < s.re}) := by
  intro a b c F
  obtain ⟨H, hH, hn, he⟩ :=
    pair_jacobi_matches_real_branch hp hq hr hpq hpr hqr hop hoq hor ha hb hc
  refine ⟨H, hH, hn, ?_⟩
  apply Filter.EventuallyEq.symm
  apply analytic_eq_on_right_half_ball _ hH (he.mono fun _ h ↦ h.symm)
  intro s hs
  have ht : 1 < s.re := hs
  have hslit : s - 1 ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr ht
  exact
    ((analyticAt_id.sub analyticAt_const).cpow analyticAt_const hslit).mul
      (pair_euler_series_analytic (fun l ↦ pairEulerKind (a l) (b l) (c l)) s hs)

/-- The fourth power of the extended branch at one is the product of the
three L-values there, by the unit residue of zeta. -/
public theorem pair_jacobi_branch_value {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hop : Odd p)
    (hoq : Odd q) (hor : Odd r)
    (ha : NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq) ≠ 1)
    (hb : NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor) ≠ 1)
    (hc : NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor) ≠ 1) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor)
    let F := fun s : ℂ ↦
      LSeries (fun n ↦ (pairEulerCoeff (fun l ↦ (pairEulerKind (a l) (b l) (c l)).coeff) n : ℂ)) s
    ∃ H : ℂ → ℂ,
      AnalyticAt ℂ H 1 ∧
        H 1 ^ 4 = a.LFunction 1 * b.LFunction 1 * c.LFunction 1 ∧
        Filter.Eventually (fun s : ℂ ↦ H s = (s - 1) ^ (1 / 4 : ℂ) * F s)
          (nhdsWithin 1 {s : ℂ | 1 < s.re}) := by
  intro a b c F
  obtain ⟨H, hH, _, he⟩ := pair_jacobi_matches_branch hp hq hr hpq hpr hqr hop hoq hor ha hb hc
  refine ⟨H, hH, ?_, he⟩
  let g := fun s : ℂ ↦
    Function.update (fun z : ℂ ↦ (z - 1) * riemannZeta z) 1 1 s * a.LFunction s * b.LFunction s *
      c.LFunction s
  have hg : ContinuousAt g 1 :=
    (((regularized_zeta_analytic_at_one.continuousAt.mul
              ((DirichletCharacter.differentiable_LFunction ha) 1).continuousAt).mul
          ((DirichletCharacter.differentiable_LFunction hb) 1).continuousAt).mul
      ((DirichletCharacter.differentiable_LFunction hc) 1).continuousAt)
  have hcast :
    Filter.Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
      (nhdsWithin 1 {s : ℂ | 1 < s.re}) := by
    apply Filter.tendsto_inf.2
    refine ⟨?_, Filter.tendsto_principal.2 ?_⟩
    · have ht :=
        (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).continuousWithinAt (s := Set.Ioi 1)
      exact Complex.ofReal_one ▸ ht.tendsto
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact Complex.ofReal_re σ ▸ (Set.mem_Ioi.mp hσ)
  have hleft :=
    (hH.continuousAt.pow 4).tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (1 : ℂ) {s | 1 < s.re} ≤ nhds 1)
  have hright :=
    hg.tendsto.mono_left (nhdsWithin_le_nhds : nhdsWithin (1 : ℂ) {s | 1 < s.re} ≤ nhds 1)
  have hall : Filter.Eventually (fun s : ℂ ↦ H s ^ 4 = g s) (nhdsWithin 1 {s : ℂ | 1 < s.re}) := by
    filter_upwards [he, self_mem_nhdsWithin] with s hm hs
    have hs' : 1 < s.re := hs
    have hn' : s ≠ 1 := fun h ↦ by
      rw [h, Complex.one_re] at hs'; exact lt_irrefl _ hs'
    have hF := pair_jacobi_series_fourth hp hq hr hpq hpr hqr hop hoq hor hs'
    change F s ^ 4 = _ at hF
    rw [hm, mul_pow, ← Complex.cpow_mul_nat, hF]
    norm_num only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num only : (4 : ℂ) ≠ 0),
      Complex.cpow_one]
    simp only [g, Function.update_of_ne hn', a.LFunction_eq_LSeries hs', b.LFunction_eq_LSeries hs',
      c.LFunction_eq_LSeries hs']
    ring
  have hvalue :=
    tendsto_nhds_unique (hleft.comp hcast) ((hright.congr' (hall.mono fun _ h ↦ h.symm)).comp hcast)
  simpa only [Pi.pow_apply, g, Function.update_self, one_mul] using hvalue

/-- The regularized Jacobi series equals its branch value at one up to an error
bounded by a constant times the distance to one in the right half-plane. -/
public theorem pair_jacobi_local_error {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hop : Odd p)
    (hoq : Odd q) (hor : Odd r)
    (ha : NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq) ≠ 1)
    (hb : NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor) ≠ 1)
    (hc : NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor) ≠ 1) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor)
    let F := fun s : ℂ ↦
      LSeries (fun n ↦ (pairEulerCoeff (fun l ↦ (pairEulerKind (a l) (b l) (c l)).coeff) n : ℂ)) s
    ∃ A : ℂ,
      ∃ C : ℝ,
        0 ≤ C ∧
          A ^ 4 = a.LFunction 1 * b.LFunction 1 * c.LFunction 1 ∧
          Filter.Eventually (fun s : ℂ ↦ ‖(s - 1) ^ (1 / 4 : ℂ) * F s - A‖ ≤ C * ‖s - 1‖)
            (nhdsWithin 1 {s : ℂ | 1 < s.re}) := by
  intro a b c F
  obtain ⟨H, hH, hv, he⟩ := pair_jacobi_branch_value hp hq hr hpq hpr hqr hop hoq hor ha hb hc
  obtain ⟨C, hC, hbound⟩ := hH.differentiableAt.isBigO_sub.exists_nonneg
  refine ⟨H 1, C, hC, hv, ?_⟩
  filter_upwards [he, nhdsWithin_le_nhds hbound.bound] with s hs hb
  rw [← hs]
  exact hb

/-- When the coefficients through `N` are one, the difference from zeta is
bounded by its absolute tail throughout the half-plane `Re s > 1`. -/
public theorem pair_euler_zeta_tail (kind : ℕ → PairEulerKind) {s : ℂ} (hs : 1 < s.re) {N : ℕ}
    (hprefix : ∀ n ≤ N, pairEulerCoeff (fun p ↦ (kind p).coeff) n = 1) :
    ‖LSeries (fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)) s - riemannZeta s‖ ≤
      ∑' n : ℕ, if N < n then ((n : ℝ) ^ s.re)⁻¹ else 0 := by
  let a := fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)
  have ha := pair_euler_series_summable kind hs
  have h1 := LSeriesSummable_one_iff.mpr hs
  rw [← LSeries_one_eq_riemannZeta hs, ← LSeries_sub ha h1, LSeries]
  have hb (n : ℕ) :
    (if N < n then ((n : ℝ) ^ s.re)⁻¹ else 0) =
      (Set.Ioi N).indicator (fun n ↦ ‖LSeries.term 1 s n‖) n := by
    by_cases h : N < n
    · rw [ite_eq_left h, Set.indicator_of_mem (Set.mem_Ioi.mpr h), LSeries.norm_term_eq,
        ite_eq_right (Nat.ne_zero_of_lt h)]
      simp only [Pi.one_apply, norm_one, one_div]
    · rw [ite_eq_right h, Set.indicator_of_notMem (fun hn ↦ h (Set.mem_Ioi.mp hn))]
  have hf := (h1.norm.indicator (Set.Ioi N)).congr (fun n ↦ (hb n).symm)
  have hterm (n : ℕ) : ‖LSeries.term (a - 1) s n‖ ≤ if N < n then ((n : ℝ) ^ s.re)⁻¹ else 0 := by
    by_cases hn : n ≤ N
    · rw [ite_eq_right (not_lt.mpr hn)]
      simp only [LSeries.norm_term_eq, Pi.sub_apply, Pi.one_apply, a, hprefix n hn, Rat.cast_one,
        sub_self, norm_zero, zero_div, ite_self, le_refl]
    · have hpos : 0 < n := (Nat.zero_le N).trans_lt (lt_of_not_ge hn)
      rw [ite_eq_left (lt_of_not_ge hn), LSeries.norm_term_eq, ite_eq_right hpos.ne', ← one_div]
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      have h := pair_euler_global_mem kind n
      change ‖(pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ) - 1‖ ≤ 1
      rw [← Rat.cast_one (α := ℂ), ← Rat.cast_sub, Complex.norm_ratCast, Rat.cast_sub, Rat.cast_one,
        abs_of_nonpos
          (sub_nonpos.mpr
            (by exact_mod_cast h.2 : (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℝ) ≤ 1))]
      have hh : 0 ≤ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℝ) := Rat.cast_nonneg.mpr h.1
      linarith only [hh]
  have hsum := hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hterm hf)

/-- Passage of every prime base through the cutoff gives the zeta tail bound
starting at any integer at most that cutoff. -/
public theorem pair_euler_zeta_tail_of_pass {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ}
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    {s : ℂ} (hs : 1 < s.re) {N : ℕ} (hN : (N : ℝ) ≤ X) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    ‖LSeries (fun m ↦ (pairEulerCoeff (fun l ↦ (pairEulerKind (a l) (b l) (c l)).coeff) m : ℂ)) s -
          riemannZeta s‖ ≤
      ∑' m : ℕ, if N < m then ((m : ℝ) ^ s.re)⁻¹ else 0 := by
  intro a b c
  apply pair_euler_zeta_tail _ hs
  intro m hm
  exact pair_euler_coeff_of_pass hn ho hu hprod hp hq hr hpass ((Nat.cast_le.mpr hm).trans hN)

/-- The integral test bounds the absolute zeta tail by an explicit function
of the positive integer cutoff and the real part of the exponent. -/
public theorem zeta_tail_rpow_le {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, if N < n then ((n : ℝ) ^ σ)⁻¹ else 0) ≤ (N : ℝ) ^ (1 - σ) / (σ - 1) := by
  let f := fun x : ℝ ↦ x ^ (-σ)
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs : -σ < -1 := neg_lt_neg hσ
  have hm : AntitoneOn f (Set.Ici (N : ℝ)) := by
    intro x hx y hy hxy
    exact
      Real.rpow_le_rpow_of_nonpos (hp.trans_le hx) hxy (neg_nonpos.mpr (zero_lt_one.trans hσ).le)
  have hi := integrableOn_Ioi_rpow_of_lt hs hp
  have hn : ∀ x ∈ Set.Ioi (N : ℝ), 0 ≤ f x := fun x hx ↦
    Real.rpow_nonneg (hp.trans (Set.mem_Ioi.mp hx)).le _
  have hb := hm.tsum_comp_add_le_integral N hi hn
  have hsum := (LSeriesSummable_one_iff.mpr (show 1 < (σ : ℂ).re from hσ)).norm
  let g := fun n : ℕ ↦ if N < n then ((n : ℝ) ^ σ)⁻¹ else 0
  have hg : Summable g := by
    apply (hsum.indicator (Set.Ioi N)).congr
    intro n
    by_cases h : N < n
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h), LSeries.norm_term_eq,
        ite_eq_right (Nat.ne_zero_of_lt h)]
      simp only [g, ite_eq_left h, Pi.one_apply, norm_one, Complex.ofReal_re, one_div]
    · simp only [Set.indicator_of_notMem (fun hn ↦ h (Set.mem_Ioi.mp hn)), g, ite_eq_right h]
  have hz : ∑ n ∈ Finset.range (N + 1), g n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    exact ite_eq_right (not_lt.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
  rw [← hg.sum_add_tsum_nat_add (N + 1), hz, zero_add]
  have he (n : ℕ) : g (n + (N + 1)) = f (n + N + 1 : ℕ) := by
    rw [← Nat.add_assoc]
    have hv : N < n + N + 1 := Nat.lt_succ_of_le (Nat.le_add_left N n)
    simp only [g, f, ite_eq_left hv, Real.rpow_neg (Nat.cast_nonneg _)]
  simp_rw [he]
  apply hb.trans_eq
  rw [integral_Ioi_rpow_of_lt hs hp, show -σ + 1 = 1 - σ by ring, show 1 - σ = -(σ - 1) by ring,
    neg_div_neg_eq]

/-- Passage through the cutoff bounds the difference from zeta by the
explicit integral tail at every positive integer below the cutoff. -/
public theorem pair_euler_zeta_bound_of_pass {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ}
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    {s : ℂ} (hs : 1 < s.re) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ X) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    ‖LSeries (fun m ↦ (pairEulerCoeff (fun l ↦ (pairEulerKind (a l) (b l) (c l)).coeff) m : ℂ)) s -
          riemannZeta s‖ ≤
      (N : ℝ) ^ (1 - s.re) / (s.re - 1) := by
  exact
    (pair_euler_zeta_tail_of_pass hn ho hu hprod hp hq hr hpass hs hN).trans
      (zeta_tail_rpow_le hN₀ hs)

end PseudoPrime.PrimeTestBounds.MillerRabin
