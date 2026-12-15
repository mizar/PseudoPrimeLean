/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.BranchLogRoot
import PseudoPrime.LLS.PaperStatements.LogLValueBounds
import PseudoPrime.LLS.PaperStatements.ReciprocalGapFullEndpoint
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PointwiseReciprocalLowerBound
import PseudoPrime.AnalyticNumberTheory.DirichletL.CompletedEndpointDifference
import PseudoPrime.AnalyticNumberTheory.DirichletL.CompletedVariableGapBounds
import Mathlib.Analysis.Convex.Contractible
import PseudoPrime.AnalyticNumberTheory.General.LogarithmicEndpoints
import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticTripleConductors
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
import Mathlib.Topology.Algebra.InfiniteSum.Field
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
public inductive PairKind
  | split
  | inert
  | ramifiedSplit
  | ramifiedInert

/-- Return the degree-`k` coefficient of the local fourth-root factor. -/
public def PairKind.coeff : PairKind → ℕ → ℚ
  | .split, _ => 1
  | .inert, k => if 2 ∣ k then eulerBinomial (1 / 2) (k / 2) else 0
  | .ramifiedSplit, k => eulerBinomial (1 / 2) k
  | .ramifiedInert, k => if 2 ∣ k then eulerBinomial (1 / 4) (k / 2) else 0

/-- Every coefficient assembled from the four local factor types lies in the unit interval. -/
public theorem pair_euler_global_mem (kind : ℕ → PairKind) (n : ℕ) :
    pairEulerCoeff (fun p ↦ (kind p).coeff) n ∈ Set.Icc 0 1 := by
  apply pair_euler_coeff_mem
  intro p _
  cases kind p
  · exact ⟨zero_le_one, le_rfl⟩
  · exact euler_even_binomial_mem (by constructor <;> norm_num only) _
  · exact euler_binomial_mem (by constructor <;> norm_num only) _
  · exact euler_even_binomial_mem (by constructor <;> norm_num only) _

/-- If every prime factor is split, the assembled coefficient equals one. -/
public theorem pair_euler_global_eq_one (kind : ℕ → PairKind) (n : ℕ)
    (h : ∀ p ∈ n.primeFactors, kind p = .split) :
    pairEulerCoeff (fun p ↦ (kind p).coeff) n = 1 := by
  apply pair_euler_coeff_eq_one
  intro p hp
  rw [h p hp]
  rfl

/-- Choose the local Euler factor from the three pair-character values.
With a vanishing pair value, a remaining value of one gives the split ramified factor. -/
public noncomputable def pairEulerKind (a b c : ℂ) : PairKind := by
  classical
    exact
    if a = 1 ∧ b = 1 ∧ c = 1 then .split
    else
      if a = 0 ∨ b = 0 ∨ c = 0 then if a = 1 ∨ b = 1 ∨ c = 1 then .ramifiedSplit else .ramifiedInert
      else .inert

/-- Three unit pair values give the split Euler factor. -/
public theorem pair_euler_kind_split {a b c : ℂ} (h : a = 1 ∧ b = 1 ∧ c = 1) :
    pairEulerKind a b c = .split := by exact ite_eq_left h

/-- Three nonzero pair values exclude both ramified Euler factors. -/
public theorem pair_euler_kind_unramified {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    pairEulerKind a b c = .split ∨ pairEulerKind a b c = .inert := by
  unfold pairEulerKind
  split
  · exact Or.inl rfl
  · rw [ite_eq_right (fun h ↦ h.elim ha (fun h' ↦ h'.elim hb hc))]
    exact Or.inr rfl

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
    rw [← mul_div_assoc, div_eq_iff hk]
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
public theorem pair_euler_series_summable (kind : ℕ → PairKind) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
  intro n _
  have h := pair_euler_global_mem kind n
  rw [Complex.norm_ratCast, abs_of_nonneg (Rat.cast_nonneg.mpr h.1)]
  exact_mod_cast h.2

/-- At a prime power the assembled coefficient is exactly the local one. -/
public theorem pair_euler_coeff_prime_pow (kind : ℕ → PairKind) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    pairEulerCoeff (fun l ↦ (kind l).coeff) (p ^ k) = (kind p).coeff k := by
  by_cases hk : k = 0
  · subst k
    cases kind p <;>
      simp only [pow_zero, pairEulerCoeff, Nat.primeFactors_one, Finset.prod_empty, PairKind.coeff,
        dvd_zero, ite_true, Nat.zero_div, eulerBinomial]
  · rw [pairEulerCoeff, Nat.primeFactors_prime_pow hk hp, Finset.prod_singleton,
      hp.factorization_pow, Finsupp.single_eq_same]

/-- Below the square of the cutoff, a prime above the cutoff has a cofactor
at most the cutoff. The cofactor is positive and coprime to that prime. -/
private theorem pair_window_cofactor {X : ℝ} {m p k : ℕ} (hm : 0 < m) (hX : 0 ≤ X)
    (hmX : (m : ℝ) ≤ X ^ 2) (hp : p.Prime) (hXp : X < (p : ℝ)) (he : m = p * k) :
    0 < k ∧ (k : ℝ) ≤ X ∧ p.Coprime k := by
  have hk : 0 < k :=
    Nat.pos_of_ne_zero fun h ↦ by
      rw [he, h, mul_zero] at hm
      exact (lt_irrefl 0) hm
  have hkX : (k : ℝ) ≤ X := by
    apply le_of_not_gt
    intro hXk
    rw [he, Nat.cast_mul, pow_two] at hmX
    exact
      (not_lt_of_ge hmX)
        (mul_lt_mul_of_pos_left hXk (Nat.cast_pos.mpr hp.pos) |>.trans_le'
          (mul_le_mul_of_nonneg_right hXp.le hX))
  exact
    ⟨hk, hkX,
      hp.coprime_iff_not_dvd.mpr fun h ↦
        (not_lt_of_ge (Nat.cast_le.mpr (Nat.le_of_dvd hk h))) (hkX.trans_lt hXp)⟩

/-- If primes through a nonnegative cutoff are split, a prime divisor above it
determines the whole coefficient up to the square of the cutoff. Only its
degree-one term contributes, since the coprime cofactor is entirely split. -/
public theorem pair_euler_coeff_of_large_prime (kind : ℕ → PairKind) {X : ℝ} {m p : ℕ} (hX : 0 ≤ X)
    (hm : 0 < m) (hmX : (m : ℝ) ≤ X ^ 2) (hs : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → kind l = .split)
    (hp : p.Prime) (hd : p ∣ m) (hXp : X < (p : ℝ)) :
    pairEulerCoeff (fun l ↦ (kind l).coeff) m = (kind p).coeff 1 := by
  obtain ⟨k, he⟩ := hd
  obtain ⟨hk, hkX, hc⟩ := pair_window_cofactor hm hX hmX hp hXp he
  have hcoef :=
    pair_euler_global_eq_one kind k fun l hl ↦
      hs l (Nat.mem_primeFactors.mp hl).1
        ((Nat.cast_le.mpr (Nat.le_of_dvd hk (Nat.mem_primeFactors.mp hl).2.1)).trans hkX)
  rw [he, pair_euler_coeff_mul _ hp.ne_zero hk.ne' hc, hcoef, mul_one]
  simpa only [pow_one] using pair_euler_coeff_prime_pow kind hp 1

/-- When every relevant prime is unramified and small primes split, the
coefficient below the squared cutoff is zero precisely at multiples of an
inert prime above the cutoff. Otherwise all prime factors contribute one. -/
public theorem pair_euler_window_coeff (kind : ℕ → PairKind) {X : ℝ} {m : ℕ} (hX : 0 ≤ X)
    (hm : 0 < m) (hmX : (m : ℝ) ≤ X ^ 2) (hs : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → kind l = .split)
    (hu : ∀ l : ℕ, l.Prime → l ∣ m → kind l = .split ∨ kind l = .inert) :
    pairEulerCoeff (fun l ↦ (kind l).coeff) m =
      (by
        classical
          exact if ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ X < (p : ℝ) ∧ kind p = .inert then 0 else 1) := by
  classical
  split
  · rename_i h
    obtain ⟨p, hp, hd, hXp, hi⟩ := h
    rw [pair_euler_coeff_of_large_prime kind hX hm hmX hs hp hd hXp, hi]
    decide
  · rename_i h
    apply pair_euler_global_eq_one
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    rcases le_or_gt (p : ℝ) X with hle | hgt
    · exact hs p hpp hle
    · exact (hu p hpp hd).resolve_right fun hi ↦ h ⟨p, hpp, hd, hgt, hi⟩

/-- For a finite interval below the squared cutoff, the weighted loss from
unit coefficients is exactly the sum over multiples of large inert primes. -/
public theorem pair_euler_window_deficit (kind : ℕ → PairKind) {X : ℝ} {N : ℕ} (hX : 0 ≤ X)
    (hN : (N : ℝ) ≤ X ^ 2) (w : ℕ → ℝ) (hs : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → kind l = .split)
    (hu : ∀ l : ℕ, l.Prime → l ≤ N → kind l = .split ∨ kind l = .inert) :
    (∑ m ∈ Finset.Icc 1 N, (1 - (pairEulerCoeff (fun l ↦ (kind l).coeff) m : ℝ)) * w m) =
      (by
        classical
          exact
          ∑
            m ∈
              (Finset.Icc 1 N).filter
                (fun m ↦ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ X < (p : ℝ) ∧ kind p = .inert),
            w m) := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨hm₁, hmN⟩ := Finset.mem_Icc.mp hm
  rw [pair_euler_window_coeff kind hX hm₁ ((Nat.cast_le.mpr hmN).trans hN) hs
      (fun l hl hd ↦ hu l hl ((Nat.le_of_dvd hm₁ hd).trans hmN))]
  split <;> simp only [Rat.cast_zero, Rat.cast_one, sub_zero, sub_self, one_mul, zero_mul]

/-- Below the squared cutoff, regroup the inert multiples by their unique
prime divisor above the cutoff and then by the positive cofactor. -/
public theorem pair_euler_sum_by_inert_prime (kind : ℕ → PairKind) {X : ℝ} {N : ℕ} (hX : 0 ≤ X)
    (hN : (N : ℝ) ≤ X ^ 2) (w : ℕ → ℝ) : by
    classical
      exact
      (∑
          m ∈
            (Finset.Icc 1 N).filter
              (fun m ↦ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ X < (p : ℝ) ∧ kind p = .inert),
          w m) =
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ) ∧ kind p = .inert),
          ∑ k ∈ Finset.Icc 1 (N / p), w (p * k) := by
  classical
  let P := (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ) ∧ kind p = .inert)
  let M := fun p : ℕ ↦ (Finset.Icc 1 (N / p)).image (fun k ↦ p * k)
  have hmem {p m : ℕ} (hp : p.Prime) : m ∈ M p ↔ 0 < m ∧ m ≤ N ∧ p ∣ m := by
    constructor
    · intro h
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hk₀, hkN⟩ := Finset.mem_Icc.mp hk
      exact
        ⟨Nat.mul_pos hp.pos hk₀, by
          simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hkN, dvd_mul_right p k⟩
    · rintro ⟨hm₀, hmN, k, rfl⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hm₀.ne')
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa only [Nat.mul_comm] using hmN)
  have hcover :
    P.biUnion M =
      (Finset.Icc 1 N).filter
        (fun m ↦ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ X < (p : ℝ) ∧ kind p = .inert) := by
    ext m
    rw [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨p, hp, hm⟩
      obtain ⟨_, hpp, hXp, hi⟩ := Finset.mem_filter.mp hp
      obtain ⟨hm₀, hmN, hd⟩ := (hmem hpp).mp hm
      exact ⟨⟨hm₀, hmN⟩, p, hpp, hd, hXp, hi⟩
    · rintro ⟨⟨hm₀, hmN⟩, p, hp, hd, hXp, hi⟩
      exact
        ⟨p,
          Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hp.one_le, (Nat.le_of_dvd hm₀ hd).trans hmN⟩, hp, hXp, hi⟩,
          (hmem hp).mpr ⟨hm₀, hmN, hd⟩⟩
  have hdis : (↑P : Set ℕ).PairwiseDisjoint M := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro m hmp hmq
    obtain ⟨_, hpp, hXp, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hqp, hXq, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hm₀, hmN, k, he⟩ := (hmem hpp).mp hmp
    have hd := ((hmem hqp).mp hmq).2.2
    obtain ⟨hk, hkX, _⟩ := pair_window_cofactor hm₀ hX ((Nat.cast_le.mpr hmN).trans hN) hpp hXp he
    rw [he] at hd
    rcases hqp.dvd_mul.mp hd with h | h
    · exact hpq ((hpp.dvd_iff_eq hqp.ne_one).mp h)
    · exact (not_lt_of_ge (Nat.cast_le.mpr (Nat.le_of_dvd hk h))) (hkX.trans_lt hXq)
  rw [← hcover, Finset.sum_biUnion hdis]
  apply Finset.sum_congr rfl
  intro p hp
  have hpp := (Finset.mem_filter.mp hp).2.1
  exact Finset.sum_image fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hpp.pos h

/-- For Dirichlet weights the finite inert contribution factors into an
inverse power of each inert prime and a partial zeta sum over its cofactors. -/
public theorem pair_euler_inert_rpow_sum (kind : ℕ → PairKind) {X : ℝ} {N : ℕ} (hX : 0 ≤ X)
    (hN : (N : ℝ) ≤ X ^ 2) (σ : ℝ) : by
    classical
      exact
      (∑
          m ∈
            (Finset.Icc 1 N).filter
              (fun m ↦ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ X < (p : ℝ) ∧ kind p = .inert),
          ((m : ℝ) ^ σ)⁻¹) =
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ) ∧ kind p = .inert),
          ((p : ℝ) ^ σ)⁻¹ * ∑ k ∈ Finset.Icc 1 (N / p), ((k : ℝ) ^ σ)⁻¹ := by
  classical
  rw [pair_euler_sum_by_inert_prime kind hX hN (fun m ↦ ((m : ℝ) ^ σ)⁻¹)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.cast_mul, ← Real.rpow_neg (mul_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg k)),
    Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg k), Real.rpow_neg (Nat.cast_nonneg p),
    Real.rpow_neg (Nat.cast_nonneg k)]

/-- At index `i`, the prime `i + 1` contributes its inverse power times
the partial zeta sum up to its largest admissible cofactor. -/
public noncomputable def pairInertWeight (N : ℕ) (σ : ℝ) (i : ℕ) : ℝ :=
  (((i + 1 : ℕ) : ℝ) ^ σ)⁻¹ * ∑ k ∈ Finset.Icc 1 (N / (i + 1)), ((k : ℝ) ^ σ)⁻¹

/-- Both the inverse power and the length of the cofactor sum decrease as
the prime index grows, so the inert weight is nonnegative and antitone. -/
private theorem pair_inert_weight_antitone (N : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    Antitone (pairInertWeight N σ) := by
  intro i j hij
  have hpos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
  have hle : (((i + 1 : ℕ) : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.succ_le_succ hij)
  have hn (k : ℕ) : 0 ≤ ((k : ℝ) ^ σ)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpow : (((j + 1 : ℕ) : ℝ) ^ σ)⁻¹ ≤ (((i + 1 : ℕ) : ℝ) ^ σ)⁻¹ := by
    rw [← Real.rpow_neg hpos.le, ← Real.rpow_neg (hpos.le.trans hle)]
    exact Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.mpr hσ)
  dsimp only [pairInertWeight]
  exact
    mul_le_mul hpow
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hk ↦
          Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hk).1,
              (Finset.mem_Icc.mp hk).2.trans
                (Nat.div_le_div_left (Nat.succ_le_succ hij) (Nat.succ_pos i))⟩)
        (fun k _ _ ↦ hn k))
      (Finset.sum_nonneg (fun k _ ↦ hn k)) (hn _)

/-- Summation by parts bounds a filtered weighted sum from its prefix
mass envelope and a nonnegative antitone multiplier. -/
private theorem inert_abel_of_mass (P : ℕ → Prop) [DecidablePred P] (N : ℕ) (u W C : ℕ → ℝ)
    (hW : Antitone W) (hW₀ : ∀ i, 0 ≤ W i)
    (hC : ∀ j ≤ N, (∑ p ∈ (Finset.Icc 1 j).filter P, u p) ≤ C j) :
    (∑ p ∈ (Finset.Icc 1 N).filter P, W (p - 1) * u p) ≤
      W (N - 1) * C N + ∑ i ∈ Finset.range (N - 1), (W i - W (i + 1)) * C (i + 1) := by
  let g := fun i : ℕ ↦ if P (i + 1) then u (i + 1) else 0
  have hmap (j : ℕ) : (Finset.range j).image (fun i ↦ i + 1) = Finset.Icc 1 j := by
    ext p
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Nat.succ_pos _, hi⟩
    · rintro ⟨hp, hj⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hp)
      exact ⟨i, hj, rfl⟩
  have hsum (j : ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ (Finset.Icc 1 j).filter P, w p * u p) = ∑ i ∈ Finset.range j, w (i + 1) * g i := by
    rw [Finset.sum_filter, ← hmap j, Finset.sum_image (fun i _ k _ h ↦ Nat.succ.inj h)]
    apply Finset.sum_congr rfl
    intro i _
    change
      (if P (i + 1) then w (i + 1) * u (i + 1) else 0) =
        w (i + 1) * (if P (i + 1) then u (i + 1) else 0)
    split <;> simp only [mul_zero]
  have hc (j : ℕ) (hj : j ≤ N) : (∑ i ∈ Finset.range j, g i) ≤ C j := by
    have h := hsum j (fun _ ↦ 1)
    simp only [one_mul] at h
    exact h ▸ hC j hj
  rw [hsum N (fun p ↦ W (p - 1))]
  simp only [Nat.add_sub_cancel]
  change (∑ i ∈ Finset.range N, W i * g i) ≤ _
  have h := Finset.sum_range_by_parts W g N
  simp only [smul_eq_mul] at h
  rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (hc N le_rfl) (hW₀ _)
  · apply Finset.sum_le_sum
    intro i hi
    rw [← neg_mul, neg_sub]
    have hin : i + 1 ≤ N := Nat.succ_le_of_lt ((Finset.mem_range.mp hi).trans_le (Nat.sub_le N 1))
    exact mul_le_mul_of_nonneg_left (hc _ hin) (sub_nonneg.mpr (hW (Nat.le_succ i)))

/-- The inert prime's cofactor weight is nonnegative at each index. -/
private theorem pair_inert_weight_nonneg (N : ℕ) (σ : ℝ) (i : ℕ) : 0 ≤ pairInertWeight N σ i :=
  mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- A cumulative upper bound for the number of inert primes gives an upper
bound for the weighted sum by finite summation by parts. The input `C j`
bounds the count of inert primes in `(X, j]`. -/
public theorem pair_inert_sum_le_of_count (kind : ℕ → PairKind) (X : ℝ) (N : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (C : ℕ → ℝ)
    (hC :
      ∀ j ≤ N, by
        classical
          exact
          ((Finset.Icc 1 j).filter (fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ) ∧ kind p = .inert)).card ≤
            C j) :
    by
    classical
      exact
      (∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ) ∧ kind p = .inert),
          ((p : ℝ) ^ σ)⁻¹ * ∑ k ∈ Finset.Icc 1 (N / p), ((k : ℝ) ^ σ)⁻¹) ≤
        pairInertWeight N σ (N - 1) * C N +
          ∑ i ∈ Finset.range (N - 1),
            (pairInertWeight N σ i - pairInertWeight N σ (i + 1)) * C (i + 1) := by
  classical
  let P := fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ) ∧ kind p = .inert
  have h :=
    inert_abel_of_mass P N (fun _ ↦ 1) (pairInertWeight N σ) C (pair_inert_weight_antitone N hσ)
      (pair_inert_weight_nonneg N σ)
      (fun j hj ↦ by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hC j hj)
  refine (le_of_eq ?_).trans h
  apply Finset.sum_congr rfl
  intro p hp
  have hp₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  rw [mul_one, pairInertWeight, Nat.sub_add_cancel hp₁]

/-- The cofactor weight divided by the logarithm of the prime index.
Clamping the logarithm at the cutoff keeps its denominator positive. -/
public noncomputable def pairInertLogWeight (N : ℕ) (σ X : ℝ) (i : ℕ) : ℝ :=
  pairInertWeight N σ i / Real.log (max X (((i + 1 : ℕ) : ℝ)))

/-- Logarithmically weighted inert counts bound the cofactor sum by
partial summation after dividing each multiplier by its own logarithm. -/
public theorem pair_inert_sum_le_of_log_mass (kind : ℕ → PairKind) {X : ℝ} (hX : 1 < X) (N : ℕ)
    {σ : ℝ} (hσ : 0 ≤ σ) (C : ℕ → ℝ)
    (hC :
      ∀ j ≤ N, by
        classical
          exact
          (∑ p ∈ (Finset.Icc 1 j).filter (fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ) ∧ kind p = .inert),
              Real.log p) ≤
            C j) :
    by
    classical
      exact
      (∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ) ∧ kind p = .inert),
          ((p : ℝ) ^ σ)⁻¹ * ∑ k ∈ Finset.Icc 1 (N / p), ((k : ℝ) ^ σ)⁻¹) ≤
        pairInertLogWeight N σ X (N - 1) * C N +
          ∑ i ∈ Finset.range (N - 1),
            (pairInertLogWeight N σ X i - pairInertLogWeight N σ X (i + 1)) * C (i + 1) := by
  classical
  let P := fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ) ∧ kind p = .inert
  let W := pairInertLogWeight N σ X
  have hlog (i : ℕ) : 0 < Real.log (max X (((i + 1 : ℕ) : ℝ))) :=
    Real.log_pos (hX.trans_le (le_max_left _ _))
  have hW₀ (i : ℕ) : 0 ≤ W i := div_nonneg (pair_inert_weight_nonneg N σ i) (hlog i).le
  have hW : Antitone W := by
    intro i j hij
    exact
      div_le_div₀ (pair_inert_weight_nonneg N σ i) (pair_inert_weight_antitone N hσ hij) (hlog i)
        (Real.log_le_log ((zero_lt_one.trans hX).trans_le (le_max_left _ _))
          (max_le_max_left _ (Nat.cast_le.mpr (Nat.succ_le_succ hij))))
  have h := inert_abel_of_mass P N (fun p ↦ Real.log p) W C hW hW₀ hC
  refine (le_of_eq ?_).trans h
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hm, _, hpX, _⟩ := Finset.mem_filter.mp hp
  dsimp only [W]
  rw [pairInertLogWeight, pairInertWeight, Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1,
    max_eq_right hpX.le, div_mul_cancel₀ _ (Real.log_pos (hX.trans hpX)).ne']

/-- In the absolute-convergence half-plane the assembled series is the product
of the local prime-power series in order of finite prime sets. -/
public theorem pair_euler_series_has_prod (kind : ℕ → PairKind) {s : ℂ} (hs : 1 < s.re) :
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
public theorem pair_euler_series_tprod (kind : ℕ → PairKind) {s : ℂ} (hs : 1 < s.re) :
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
public theorem pair_euler_local_fourth (kind : PairKind) {x : ℂ} (hx : ‖x‖ < 1) :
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
    simp only [PairKind.coeff, Rat.cast_one, one_mul, he, div_pow, one_pow]
  · rw [show (∑' k : ℕ, (PairKind.inert.coeff k : ℂ) * x ^ k) = _ from
        (euler_even_binomial_has_sum (1 / 2) hx).tsum_eq,
      h]
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Nat.cast_ofNat, Complex.cpow_two]
  · rw [show (∑' k : ℕ, (PairKind.ramifiedSplit.coeff k : ℂ) * x ^ k) = _ from
        (euler_binomial_has_sum (1 / 2) hx).tsum_eq,
      h]
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Nat.cast_ofNat, Complex.cpow_two]
  · rw [show (∑' k : ℕ, (PairKind.ramifiedInert.coeff k : ℂ) * x ^ k) = _ from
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
public theorem pair_euler_series_fourth_of_local (kind : ℕ → PairKind) {u v w : ℕ}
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
public theorem pair_euler_series_analytic (kind : ℕ → PairKind) :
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

/-- The pole-removed zeta factor times the three pair L-functions.
At one the zeta factor is replaced by its residue, which is one. -/
public noncomputable def pairRegularizedProduct {u v w : ℕ} [NeZero u] [NeZero v] [NeZero w]
    (a : DirichletCharacter ℂ u) (b : DirichletCharacter ℂ v) (c : DirichletCharacter ℂ w) (s : ℂ) :
    ℂ :=
  Function.update (fun z : ℂ ↦ (z - 1) * riemannZeta z) 1 1 s * a.LFunction s * b.LFunction s *
    c.LFunction s

/-- The pole-removed product is analytic at every complex point for nonprincipal factors. -/
private theorem pair_regularized_analytic {u v w : ℕ} [NeZero u] [NeZero v] [NeZero w]
    {a : DirichletCharacter ℂ u} {b : DirichletCharacter ℂ v} {c : DirichletCharacter ℂ w}
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (s : ℂ) :
    AnalyticAt ℂ (pairRegularizedProduct a b c) s := by
  have hz : AnalyticAt ℂ (Function.update (fun z : ℂ ↦ (z - 1) * riemannZeta z) 1 1) s := by
    by_cases hs : s = 1
    · exact hs.symm ▸ regularized_zeta_analytic_at_one
    · have hN : ∀ᶠ z : ℂ in nhds s, z ≠ 1 := isOpen_ne.mem_nhds hs
      have he :
        (Function.update (fun z : ℂ ↦ (z - 1) * riemannZeta z) 1 1) =ᶠ[nhds s]
          (fun z : ℂ ↦ (z - 1) * riemannZeta z) :=
        hN.mono fun z hz ↦ Function.update_of_ne hz _ _
      exact
        (analyticAt_congr he).mpr
          ((analyticAt_id.sub analyticAt_const).mul (analyticOn_riemannZeta s hs))
  exact
    ((hz.mul ((DirichletCharacter.differentiable_LFunction ha).analyticAt s)).mul
          ((DirichletCharacter.differentiable_LFunction hb).analyticAt s)).mul
      ((DirichletCharacter.differentiable_LFunction hc).analyticAt s)

/-- GRH excludes zeros of the regularized product in the open half-plane
to the right of the critical line when all three characters are primitive. -/
private theorem pair_regularized_ne_zero {u v w : ℕ} [NeZero u] [NeZero v] [NeZero w]
    {a : DirichletCharacter ℂ u} {b : DirichletCharacter ℂ v} {c : DirichletCharacter ℂ w}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : a.IsPrimitive)
    (hb : b.IsPrimitive) (hc : c.IsPrimitive) {s : ℂ} (hs : 1 / 2 < s.re) :
    pairRegularizedProduct a b c s ≠ 0 := by
  have hpos : 0 < s.re := (by norm_num only : (0 : ℝ) < 1 / 2).trans hs
  have hn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    χ.LFunction s ≠ 0 := fun hz ↦ hs.ne' (hGRH.zero_re_eq_half q χ hp s hz hpos)
  have hz : riemannZeta s ≠ 0 := by
    rw [← DirichletCharacter.LFunction_modOne_eq]
    exact hn 1 DirichletCharacter.isPrimitive_one_level_one
  have hreg : Function.update (fun z : ℂ ↦ (z - 1) * riemannZeta z) 1 1 s ≠ 0 := by
    by_cases h : s = 1
    · rw [h, Function.update_self]
      exact one_ne_zero
    · rw [Function.update_of_ne h]
      exact mul_ne_zero (sub_ne_zero.mpr h) hz
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hreg (hn a ha)) (hn b hb)) (hn c hc)

/-- A continuous fourth root of a nonvanishing analytic function is analytic
on the open domain. A local root with the same value identifies the branch. -/
private theorem analytic_on_of_fourth_root {U : Set ℂ} (hU : IsOpen U) {g H : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g U) (hn : ∀ s ∈ U, g s ≠ 0) (hH : ContinuousOn H U)
    (he : ∀ s ∈ U, H s ^ 4 = g s) : AnalyticOnNhd ℂ H U := by
  intro s hs
  obtain ⟨F, hF, hFs, hpow⟩ := analytic_fourth_root_near (hg s hs) (hn s hs) (he s hs)
  have hHs : H s ≠ 0 := fun hz ↦
    hn s hs ((he s hs).symm.trans (by rw [hz, zero_pow (by decide : (4 : ℕ) ≠ 0)]))
  apply (analyticAt_congr (g := F) ?_).mpr hF
  apply fourth_root_eventually_eq (hH.continuousAt (hU.mem_nhds hs)) hF.continuousAt hFs.symm hHs
  filter_upwards [hU.mem_nhds hs] with z hz
  exact (he z hz).trans (hpow z).symm

/-- Under GRH the pole-removed product has an analytic fourth root throughout
the open half-plane to the right of the critical line. -/
public theorem pair_regularized_root_GRH {u v w : ℕ} [NeZero u] [NeZero v] [NeZero w]
    {a : DirichletCharacter ℂ u} {b : DirichletCharacter ℂ v} {c : DirichletCharacter ℂ w}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : a.IsPrimitive)
    (hb : b.IsPrimitive) (hc : c.IsPrimitive) (ha₁ : a ≠ 1) (hb₁ : b ≠ 1) (hc₁ : c ≠ 1) :
    ∃ H : ℂ → ℂ,
      AnalyticOnNhd ℂ H {s : ℂ | 1 / 2 < s.re} ∧
        ∀ s ∈ {s : ℂ | 1 / 2 < s.re}, H s ^ 4 = pairRegularizedProduct a b c s := by
  let U : Set ℂ := {s : ℂ | 1 / 2 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ U := convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (1 / 2)
  let : ContractibleSpace U :=
    hconv.contractibleSpace ⟨1, by norm_num only [U, Set.mem_ofPred_eq, Complex.one_re]⟩
  have hsim : IsSimplyConnected U := show SimplyConnectedSpace U from inferInstance
  have hg : AnalyticOnNhd ℂ (pairRegularizedProduct a b c) U := fun s _ ↦
    pair_regularized_analytic ha₁ hb₁ hc₁ s
  have hn : ∀ s ∈ U, pairRegularizedProduct a b c s ≠ 0 := fun _ hs ↦
    pair_regularized_ne_zero hGRH ha hb hc hs
  have hzero : 0 ∉ pairRegularizedProduct a b c '' U := by
    rintro ⟨s, hs, he⟩
    exact hn s hs he
  obtain ⟨H, hcont, hpow⟩ :=
    Complex.exists_continuousOn_pow_eq hsim hU hg.continuousOn hzero (by decide : 4 ≠ 0)
  exact ⟨H, analytic_on_of_fourth_root hU hg hn hcont (fun s _ ↦ hpow s), fun s _ ↦ hpow s⟩

/-- The radius-one-quarter disk about one stays strictly to the right
of the critical line and has real part at most two. -/
private theorem pair_disk_bounds {s : ℂ} (hs : s ∈ Metric.closedBall 1 (1 / 4)) :
    1 / 2 < s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ 1 / 4 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hs
  have hr := Complex.abs_re_le_norm (s - 1)
  have hi := Complex.abs_im_le_norm (s - 1)
  rw [Complex.sub_re, Complex.one_re] at hr
  rw [Complex.sub_im, Complex.one_im, sub_zero] at hi
  exact
    ⟨by linarith only [(abs_le.mp (hr.trans hs)).1], by linarith only [(abs_le.mp (hr.trans hs)).2],
      hi.trans hs⟩

/-- On the disk of variable radius r the regularized logarithmic derivative has
an inverse-radius term and a term proportional to r times the conductor logarithms. -/
public theorem pair_regularized_logDeriv_radius
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ {u v w : ℕ} [NeZero u] [NeZero v] [NeZero w],
          2 ≤ u →
            2 ≤ v →
            2 ≤ w →
            ∀ (a : DirichletCharacter ℂ u) (b : DirichletCharacter ℂ v)
              (c : DirichletCharacter ℂ w),
              a.IsPrimitive →
                b.IsPrimitive →
                c.IsPrimitive →
                a ≠ 1 →
                b ≠ 1 →
                c ≠ 1 →
                ∀ r : ℝ,
                  0 < r →
                    r ≤ 1 / 4 →
                    ∀ s ∈ Metric.closedBall 1 r,
                      ‖logDeriv (pairRegularizedProduct a b c) s‖ ≤
                        C * (1 / r + r * (Real.log u + Real.log v + Real.log w)) := by
  let Z := Function.update (fun z : ℂ ↦ (z - 1) * riemannZeta z) 1 1
  have hZ (s : ℂ) : AnalyticAt ℂ Z s := by
    by_cases hs : s = 1
    · exact hs.symm ▸ regularized_zeta_analytic_at_one
    · apply
        (analyticAt_congr (g := fun z : ℂ ↦ (z - 1) * riemannZeta z) ?_).mpr
          ((analyticAt_id.sub analyticAt_const).mul (analyticOn_riemannZeta s hs))
      filter_upwards [isOpen_ne.mem_nhds hs] with z hz
      exact Function.update_of_ne hz _ _
  have hZn (s : ℂ) (hs : 1 / 2 < s.re) : Z s ≠ 0 := by
    by_cases he : s = 1
    · rw [he, show Z 1 = 1 from Function.update_self ..]
      exact one_ne_zero
    · dsimp only [Z]
      rw [Function.update_of_ne he]
      refine mul_ne_zero (sub_ne_zero.mpr he) fun hz ↦ hs.ne' ?_
      rw [← DirichletCharacter.LFunction_modOne_eq] at hz
      exact
        hGRH.zero_re_eq_half 1 1 DirichletCharacter.isPrimitive_one_level_one s hz
          ((by norm_num only : (0 : ℝ) < 1 / 2).trans hs)
  have hcont : ContinuousOn (logDeriv Z) (Metric.closedBall 1 (1 / 4)) := by
    intro s hs
    exact ((hZ s).deriv.div (hZ s) (hZn s (pair_disk_bounds hs).1)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (1 : ℂ) (1 / 4)).exists_bound_of_continuousOn hcont
  refine ⟨|B| + 336, by linarith only [abs_nonneg B], ?_⟩
  intro u v w _ _ _ hu hv hw a b c ha hb hc ha₁ hb₁ hc₁ r hr₀ hr₁ s hs
  have hsDisk : s ∈ Metric.closedBall 1 (1 / 4) := Metric.closedBall_subset_closedBall hr₁ hs
  obtain ⟨hsr, hsu, hsi⟩ := pair_disk_bounds hsDisk
  have hspos := (by norm_num only : (0 : ℝ) < 1 / 2).trans hsr
  have hn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    χ.LFunction s ≠ 0 := fun hz ↦ hsr.ne' (hGRH.zero_re_eq_half q χ hp s hz hspos)
  have hL {q : ℕ} [NeZero q] (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) : ‖logDeriv χ.LFunction s‖ ≤ 4 / r + 108 + 6 * r * Real.log q := by
    have hne' : χ⁻¹ ≠ 1 := fun he ↦ hne (inv_eq_one.mp he)
    have hF : χ.completedLFunction s ≠ 0 := fun hz ↦
      hsr.ne'
        (AnalyticNumberTheory.DirichletL.completed_zero_re_eq_half_of_RH (hGRH q χ hp) hp hne' hz)
    rw [AnalyticNumberTheory.DirichletL.L_logDeriv_sub_gamma_of_regular hne hF
        (AnalyticNumberTheory.DirichletL.gammaFactor_ne_zero_of_re_pos χ hspos)
        (AnalyticNumberTheory.DirichletL.analyticAt_gammaFactor_of_re_pos χ hspos).differentiableAt]
    have hγ := AnalyticNumberTheory.DirichletL.gammaLogDeriv_strip_linear χ hsr.le hsu
    have hD :=
      AnalyticNumberTheory.DirichletL.completedLogDeriv_disk_variable hq (hGRH q χ hp) hp hne hne'
        hr₀ hr₁ hs
    exact (norm_sub_le _ _).trans (by linarith only [hγ, hD, hsi])
  have hda := (DirichletCharacter.differentiable_LFunction ha₁) s
  have hdb := (DirichletCharacter.differentiable_LFunction hb₁) s
  have hdc := (DirichletCharacter.differentiable_LFunction hc₁) s
  change ‖logDeriv (Z * a.LFunction * b.LFunction * c.LFunction) s‖ ≤ _
  rw [logDeriv_mul (f := Z * a.LFunction * b.LFunction) (g := c.LFunction) s
      (mul_ne_zero (mul_ne_zero (hZn s hsr) (hn a ha)) (hn b hb)) (hn c hc)
      (((hZ s).differentiableAt.mul hda).mul hdb) hdc,
    logDeriv_mul (f := Z * a.LFunction) (g := b.LFunction) s (mul_ne_zero (hZn s hsr) (hn a ha))
      (hn b hb) ((hZ s).differentiableAt.mul hda) hdb,
    logDeriv_mul (f := Z) (g := a.LFunction) s (hZn s hsr) (hn a ha) (hZ s).differentiableAt hda]
  have hlog (q : ℕ) (hq : 2 ≤ q) : 0 ≤ Real.log q :=
    Real.log_nonneg (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hq))
  have hza := norm_add_le (logDeriv Z s) (logDeriv a.LFunction s)
  have hzb := norm_add_le (logDeriv Z s + logDeriv a.LFunction s) (logDeriv b.LFunction s)
  have hzc :=
    norm_add_le (logDeriv Z s + logDeriv a.LFunction s + logDeriv b.LFunction s)
      (logDeriv c.LFunction s)
  let L := Real.log u + Real.log v + Real.log w
  have hL₀ : 0 ≤ L := add_nonneg (add_nonneg (hlog u hu) (hlog v hv)) (hlog w hw)
  have hinv : 1 ≤ 1 / r := (le_div_iff₀ hr₀).mpr (by linarith only [hr₁])
  have hsum :
    ‖logDeriv Z s + logDeriv a.LFunction s + logDeriv b.LFunction s + logDeriv c.LFunction s‖ ≤
      12 / r + (|B| + 324) + 6 * (r * L) := by
    refine (hzc.trans (add_le_add (hzb.trans (add_le_add hza le_rfl)) le_rfl)).trans ?_
    apply
      (add_le_add
          (add_le_add (add_le_add ((hB s hsDisk).trans (le_abs_self B)) (hL hu a ha ha₁))
            (hL hv b hb hb₁))
          (hL hw c hc hc₁)).trans_eq
    dsimp only [L]
    ring
  exact
    hsum.trans
      (by
        have hB₀ : 0 ≤ |B| + 324 := add_nonneg (abs_nonneg _) (by norm_num only)
        have h1 := mul_le_mul_of_nonneg_left hinv hB₀
        have h2 :=
          mul_nonneg (show 0 ≤ |B| + 330 from add_nonneg (abs_nonneg _) (by norm_num only))
            (mul_nonneg hr₀.le hL₀)
        simp only [mul_one, div_eq_mul_inv, one_mul] at h1 ⊢
        nlinarith only [h1, h2])

/-- Under GRH the logarithmic derivative of the regularized product
on the disk about one is bounded by a constant times the sum of conductor logarithms. -/
public theorem pair_regularized_logDeriv_bound
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ {u v w : ℕ} [NeZero u] [NeZero v] [NeZero w],
          2 ≤ u →
            2 ≤ v →
            2 ≤ w →
            ∀ (a : DirichletCharacter ℂ u) (b : DirichletCharacter ℂ v)
              (c : DirichletCharacter ℂ w),
              a.IsPrimitive →
                b.IsPrimitive →
                c.IsPrimitive →
                a ≠ 1 →
                b ≠ 1 →
                c ≠ 1 →
                ∀ s ∈ Metric.closedBall 1 (1 / 4),
                  ‖logDeriv (pairRegularizedProduct a b c) s‖ ≤
                    C * (1 + Real.log u + Real.log v + Real.log w) := by
  obtain ⟨C, hC, h⟩ := pair_regularized_logDeriv_radius hGRH
  refine ⟨4 * C, mul_pos (by norm_num only) hC, ?_⟩
  intro u v w _ _ _ hu hv hw a b c ha hb hc ha₁ hb₁ hc₁ s hs
  apply (h hu hv hw a b c ha hb hc ha₁ hb₁ hc₁ (1 / 4) (by norm_num only) le_rfl s hs).trans
  have hlog (q : ℕ) (hq : 2 ≤ q) : 0 ≤ Real.log q :=
    Real.log_nonneg (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hq))
  have hL := add_nonneg (add_nonneg (hlog u hu) (hlog v hv)) (hlog w hw)
  nlinarith only [mul_nonneg hC.le hL]

/-- Integrate a bound for the logarithmic derivative along the radial segment
of the disk. Control the change of log modulus without choosing a logarithm branch. -/
private theorem pair_log_norm_variation {H : ℂ → ℂ} {M R : ℝ}
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall 1 R)) (hn : ∀ z ∈ Metric.closedBall 1 R, H z ≠ 0)
    (hb : ∀ z ∈ Metric.closedBall 1 R, ‖logDeriv H z‖ ≤ M) {s : ℂ}
    (hs : s ∈ Metric.closedBall 1 R) : |Real.log ‖H s‖ - Real.log ‖H 1‖| ≤ M * ‖s - 1‖ := by
  let p := fun z : ℂ ↦ 1 + z * (s - 1)
  let f := fun t : ℝ ↦ Real.log ‖H (p (t : ℂ))‖
  let D := fun t : ℝ ↦ (logDeriv H (p (t : ℂ)) * (s - 1)).re
  have hp (t : ℝ) (ht : t ∈ Set.Icc 0 1) : p (t : ℂ) ∈ Metric.closedBall 1 R := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hs ⊢
    dsimp only [p]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hs
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 1) : HasDerivAt f (D t) t := by
    have hpath : HasDerivAt p (s - 1) (t : ℂ) := by
      simpa only [p, one_mul, id_eq] using (((hasDerivAt_id (t : ℂ)).mul_const (s - 1)).const_add 1)
    have h :=
      AnalyticNumberTheory.General.hasDerivAt_log_norm_of_complex
        (((hH _ (hp t ht)).differentiableAt.hasDerivAt).comp (t : ℂ) hpath) (hn _ (hp t ht))
    have he : (deriv H (p (t : ℂ)) * (s - 1) / (H ∘ p) (t : ℂ)).re = D t := by
      dsimp only [Function.comp_apply, D, logDeriv_apply]
      congr 1
      ring
    exact he ▸ h
  have hh :=
    norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t ht ↦ (hd t ht).hasDerivWithinAt) (C :=
      M * ‖s - 1‖)
      (fun t ht ↦ by
        dsimp only [D]
        rw [Real.norm_eq_abs]
        apply (Complex.abs_re_le_norm _).trans
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb _ (hp t ⟨ht.1, ht.2.le⟩)) (norm_nonneg _))
  simpa only [f, p, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero,
    add_sub_cancel, Real.norm_eq_abs] using hh

/-- The logarithmic derivative of a fourth power is four times that of its root. -/
private theorem pair_root_logDeriv_eq {u v w : ℕ} [NeZero u] [NeZero v] [NeZero w]
    {a : DirichletCharacter ℂ u} {b : DirichletCharacter ℂ v} {c : DirichletCharacter ℂ w}
    {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H {s : ℂ | 1 / 2 < s.re})
    (hpow : ∀ s, 1 / 2 < s.re → H s ^ 4 = pairRegularizedProduct a b c s) {z : ℂ}
    (hz : 1 / 2 < z.re) : logDeriv (pairRegularizedProduct a b c) z = (4 : ℂ) * logDeriv H z := by
  have hopen : IsOpen {z : ℂ | 1 / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have he : (fun s ↦ H s ^ (4 : ℕ)) =ᶠ[nhds z] pairRegularizedProduct a b c := by
    filter_upwards [hopen.mem_nhds (hz)] with y hy
    exact hpow y hy
  have hsame : logDeriv (fun s ↦ H s ^ (4 : ℕ)) z = logDeriv (pairRegularizedProduct a b c) z := by
    rw [logDeriv_apply, logDeriv_apply, he.deriv_eq, hpow z hz]
  rw [← hsame, logDeriv_fun_pow (hH z (hz)).differentiableAt]
  norm_cast

/-- A fourth root of the regularized product varies in log modulus by at most
a constant times the distance from one times the sum of conductor logarithms.
The estimate applies to the branch matching the Dirichlet series under GRH. -/
public theorem pair_root_log_norm_variation
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ {u v w : ℕ} [NeZero u] [NeZero v] [NeZero w],
          2 ≤ u →
            2 ≤ v →
            2 ≤ w →
            ∀ (a : DirichletCharacter ℂ u) (b : DirichletCharacter ℂ v)
              (c : DirichletCharacter ℂ w),
              a.IsPrimitive →
                b.IsPrimitive →
                c.IsPrimitive →
                a ≠ 1 →
                b ≠ 1 →
                c ≠ 1 →
                ∀ (H : ℂ → ℂ),
                  AnalyticOnNhd ℂ H {s : ℂ | 1 / 2 < s.re} →
                    (∀ s, 1 / 2 < s.re → H s ^ 4 = pairRegularizedProduct a b c s) →
                    ∀ s ∈ Metric.closedBall 1 (1 / 4),
                      |Real.log ‖H s‖ - Real.log ‖H 1‖| ≤
                        C * (1 + Real.log u + Real.log v + Real.log w) * ‖s - 1‖ := by
  obtain ⟨A, hA, hbound⟩ := pair_regularized_logDeriv_bound hGRH
  refine ⟨A / 4, div_pos hA (by norm_num only), ?_⟩
  intro u v w _ _ _ hu hv hw a b c ha hb hc ha₁ hb₁ hc₁ H hH hpow s hs
  have hsub : Metric.closedBall (1 : ℂ) (1 / 4) ⊆ {z : ℂ | 1 / 2 < z.re} := fun _ hz ↦
    (pair_disk_bounds hz).1
  have hn (z : ℂ) (hz : z ∈ Metric.closedBall 1 (1 / 4)) : H z ≠ 0 := by
    intro hzero
    have he := hpow z (hsub hz)
    rw [hzero, zero_pow (by decide : (4 : ℕ) ≠ 0)] at he
    exact pair_regularized_ne_zero hGRH ha hb hc (hsub hz) he.symm
  apply pair_log_norm_variation (hH.mono hsub) hn _ hs
  intro z hz
  have hd := pair_root_logDeriv_eq hH hpow (hsub hz)
  have h := hbound hu hv hw a b c ha hb hc ha₁ hb₁ hc₁ z hz
  rw [hd, norm_mul, Complex.norm_ofNat] at h
  linarith only [h]

/-- For a disk of radius r at most one quarter, GRH bounds the change of log modulus
of a fourth-root branch by a constant times 1 + r² times the sum of conductor logarithms.
In particular the bound is uniform at radii of order the inverse square root of that sum. -/
public theorem pair_root_log_norm_radius
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ {u v w : ℕ} [NeZero u] [NeZero v] [NeZero w],
          2 ≤ u →
            2 ≤ v →
            2 ≤ w →
            ∀ (a : DirichletCharacter ℂ u) (b : DirichletCharacter ℂ v)
              (c : DirichletCharacter ℂ w),
              a.IsPrimitive →
                b.IsPrimitive →
                c.IsPrimitive →
                a ≠ 1 →
                b ≠ 1 →
                c ≠ 1 →
                ∀ (H : ℂ → ℂ),
                  AnalyticOnNhd ℂ H {s : ℂ | 1 / 2 < s.re} →
                    (∀ s, 1 / 2 < s.re → H s ^ 4 = pairRegularizedProduct a b c s) →
                    ∀ r : ℝ,
                      0 < r →
                        r ≤ 1 / 4 →
                        ∀ s ∈ Metric.closedBall 1 r,
                          |Real.log ‖H s‖ - Real.log ‖H 1‖| ≤
                            C * (1 + r ^ 2 * (Real.log u + Real.log v + Real.log w)) := by
  obtain ⟨A, hA, hbound⟩ := pair_regularized_logDeriv_radius hGRH
  refine ⟨A / 4, div_pos hA (by norm_num only), ?_⟩
  intro u v w _ _ _ hu hv hw a b c ha hb hc ha₁ hb₁ hc₁ H hH hpow r hr₀ hr₁ s hs
  let L := Real.log u + Real.log v + Real.log w
  let M := (A / 4) * (1 / r + r * L)
  have hsub : Metric.closedBall (1 : ℂ) r ⊆ {z : ℂ | 1 / 2 < z.re} := fun _ hz ↦
    (pair_disk_bounds (Metric.closedBall_subset_closedBall hr₁ hz)).1
  have hn (z : ℂ) (hz : z ∈ Metric.closedBall 1 r) : H z ≠ 0 := by
    intro hzero
    have he := hpow z (hsub hz)
    rw [hzero, zero_pow (by decide : (4 : ℕ) ≠ 0)] at he
    exact pair_regularized_ne_zero hGRH ha hb hc (hsub hz) he.symm
  have hb' (z : ℂ) (hz : z ∈ Metric.closedBall 1 r) : ‖logDeriv H z‖ ≤ M := by
    have h := hbound hu hv hw a b c ha hb hc ha₁ hb₁ hc₁ r hr₀ hr₁ z hz
    rw [pair_root_logDeriv_eq hH hpow (hsub hz), norm_mul, Complex.norm_ofNat] at h
    dsimp only [M, L]
    linarith only [h]
  have hlog (q : ℕ) (hq : 2 ≤ q) : 0 ≤ Real.log q :=
    Real.log_nonneg (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hq))
  have hL : 0 ≤ L := add_nonneg (add_nonneg (hlog u hu) (hlog v hv)) (hlog w hw)
  have hM : 0 ≤ M := by
    exact
      mul_nonneg (div_nonneg hA.le (by norm_num only))
        (add_nonneg (one_div_nonneg.mpr hr₀.le) (mul_nonneg hr₀.le hL))
  have hdist := Metric.mem_closedBall.mp hs
  rw [dist_eq_norm] at hdist
  calc
    _ ≤ M * ‖s - 1‖ := pair_log_norm_variation (hH.mono hsub) hn hb' hs
    _ ≤ M * r := mul_le_mul_of_nonneg_left hdist hM
    _ = _ := by
      change A / 4 * (1 / r + r * L) * r = A / 4 * (1 + r ^ 2 * L)
      rw [mul_assoc, add_mul, div_mul_cancel₀ _ hr₀.ne']
      ring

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
public theorem pair_euler_series_real_nonneg (kind : ℕ → PairKind) {σ : ℝ} (hσ : 1 < σ) :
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

/-- A local factor at a real exponent above one has norm at least one.
For a split prime it is the full geometric factor at that prime. -/
private theorem pair_euler_real_local (kind : PairKind) (p : Nat.Primes) {σ : ℝ} (hσ : 1 < σ) :
    let F := ∑' k : ℕ, (kind.coeff k : ℂ) / (p.val : ℂ) ^ (k * (σ : ℂ))
    1 ≤ ‖F‖ ∧ (kind = .split → ‖F‖ = (1 - (p.val : ℝ) ^ (-σ))⁻¹) := by
  intro F
  let x := (p.val : ℝ) ^ (-σ)
  have hx₀ : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx₁ : x < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr p.property.one_lt)
      (by linarith only [hσ])
  have hc (k : ℕ) : 0 ≤ (kind.coeff k : ℝ) ∧ (kind.coeff k : ℝ) ≤ 1 := by
    have h := pair_euler_global_mem (fun _ ↦ kind) (p.val ^ k)
    rw [pair_euler_coeff_prime_pow _ p.property] at h
    exact ⟨Rat.cast_nonneg.mpr h.1, by exact_mod_cast h.2⟩
  have ht (k : ℕ) :
    (kind.coeff k : ℂ) / (p.val : ℂ) ^ (k * (σ : ℂ)) = (((kind.coeff k : ℝ) * x ^ k : ℝ) : ℂ) := by
    rw [Complex.cpow_nat_mul, div_eq_mul_inv, ← inv_pow, ← Complex.cpow_neg]
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ratCast]
    congr 2
    simpa only [x, Complex.ofReal_natCast, Complex.ofReal_neg] using
      (Complex.ofReal_cpow (Nat.cast_nonneg p.val) (-σ)).symm
  have hF : F = Complex.ofReal (∑' k : ℕ, (kind.coeff k : ℝ) * x ^ k) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr ht
  have hs :=
    (summable_geometric_of_lt_one hx₀ hx₁).of_nonneg_of_le
      (fun k ↦ mul_nonneg (hc k).1 (pow_nonneg hx₀ k))
      (fun k ↦ mul_le_of_le_one_left (pow_nonneg hx₀ k) (hc k).2)
  have hn : ‖F‖ = ∑' k : ℕ, (kind.coeff k : ℝ) * x ^ k := by
    rw [hF, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg (fun k ↦ mul_nonneg (hc k).1 (pow_nonneg hx₀ k)))]
  rw [hn]
  constructor
  · have h := hs.sum_le_tsum ({0} : Finset ℕ) (fun k _ ↦ mul_nonneg (hc k).1 (pow_nonneg hx₀ k))
    have hz : kind.coeff 0 = 1 := by
      cases kind <;> norm_num only [PairKind.coeff, dvd_zero, ite_true, Nat.zero_div, eulerBinomial]
    simpa only [Finset.sum_singleton, hz, Rat.cast_one, pow_zero, mul_one] using h
  · rintro rfl
    simp only [PairKind.coeff, Rat.cast_one, one_mul, x]
    exact tsum_geometric_of_lt_one hx₀ hx₁

/-- The real value of the fourth-root series dominates the finite Euler product
on any set of split primes. Omitted local factors have norm at least one. -/
public theorem pair_euler_split_product_le (kind : ℕ → PairKind) (P : Finset Nat.Primes)
    (hP : ∀ p ∈ P, kind p.val = .split) {σ : ℝ} (hσ : 1 < σ) :
    ∏ p ∈ P, (1 - (p.val : ℝ) ^ (-σ))⁻¹ ≤
      (LSeries (fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)) (σ : ℂ)).re := by
  let F := LSeries (fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)) (σ : ℂ)
  let W (p : Nat.Primes) := ‖∑' k : ℕ, ((kind p.val).coeff k : ℂ) / (p.val : ℂ) ^ (k * (σ : ℂ))‖
  have hprod : HasProd W ‖F‖ :=
    (pair_euler_series_has_prod kind (s := (σ : ℂ)) (Complex.ofReal_re σ ▸ hσ)).norm
  have hn := pair_euler_series_real_nonneg kind hσ
  have hF : F = (F.re : ℂ) := Complex.ext rfl hn.1
  calc
    _ = ∏ p ∈ P, W p := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      exact ((pair_euler_real_local (kind p.val) p hσ).2 (hP p hp)).symm
    _ ≤ ‖F‖ := by
      rw [← hprod.tprod_eq]
      exact
        hprod.multipliable.prod_le_tprod_of_nonneg (fun _ _ ↦ norm_nonneg _)
          (fun p _ ↦ (pair_euler_real_local (kind p.val) p hσ).1)
    _ = ‖(F.re : ℂ)‖ := congrArg norm hF
    _ = F.re := (Complex.norm_real _).trans (Real.norm_of_nonneg hn.2)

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

/-- The pole-normalized Jacobi Euler series extends analytically across one
to the half-plane Re s > 1/2 under GRH. Normalize the fourth root at two
and use the identity theorem to match the full region of absolute convergence. -/
public theorem pair_jacobi_continues_GRH {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hop : Odd p) (hoq : Odd q)
    (hor : Odd r) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hop.mul hoq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hop.mul hor)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hoq.mul hor)
    a.IsPrimitive →
      b.IsPrimitive →
      c.IsPrimitive →
      a ≠ 1 →
      b ≠ 1 →
      c ≠ 1 →
      ∃ H : ℂ → ℂ,
        AnalyticOnNhd ℂ H {s : ℂ | 1 / 2 < s.re} ∧
          (∀ s, 1 / 2 < s.re → H s ^ 4 = pairRegularizedProduct a b c s) ∧
          ∀ s,
            1 < s.re →
              H s =
                (s - 1) ^ (1 / 4 : ℂ) *
                  LSeries
                    (fun m ↦
                      (pairEulerCoeff (fun l ↦ (pairEulerKind (a l) (b l) (c l)).coeff) m : ℂ))
                    s := by
  intro a b c ha hb hc ha₁ hb₁ hc₁
  obtain ⟨H, hH, hpow⟩ := pair_regularized_root_GRH hGRH ha hb hc ha₁ hb₁ hc₁
  let V := {s : ℂ | 1 < s.re}
  let kind := fun l : ℕ ↦ pairEulerKind (a l) (b l) (c l)
  let F := fun s : ℂ ↦
    (s - 1) ^ (1 / 4 : ℂ) * LSeries (fun m ↦ (pairEulerCoeff (fun l ↦ (kind l).coeff) m : ℂ)) s
  have hV : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ V := convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 1
  have h2 : (2 : ℂ) ∈ V := by norm_num only [V, Set.mem_ofPred_eq, Complex.re_ofNat]
  have hsub : V ⊆ {s : ℂ | 1 / 2 < s.re} := fun _ hs ↦ (by norm_num only : (1 / 2 : ℝ) < 1).trans hs
  have hF₄ (s) (hs : s ∈ V) : F s ^ (4 : ℕ) = pairRegularizedProduct a b c s := by
    have hs' : 1 < s.re := hs
    have hn : s ≠ 1 := fun h ↦ hs'.ne' (h ▸ Complex.one_re)
    have h := pair_jacobi_series_fourth hp hq hr hpq hpr hqr hop hoq hor hs'
    dsimp only [F, kind, pairRegularizedProduct]
    rw [mul_pow, ← Complex.cpow_mul_nat]
    norm_num only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num only : (4 : ℂ) ≠ 0),
      Complex.cpow_one, Function.update_of_ne hn]
    rw [h, a.LFunction_eq_LSeries hs', b.LFunction_eq_LSeries hs', c.LFunction_eq_LSeries hs']
    ring
  have hF : AnalyticOnNhd ℂ F V := by
    intro s hs
    have hslit : s - 1 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr
        (Or.inl
          (by
            rw [Complex.sub_re, Complex.one_re]; exact sub_pos.mpr hs))
    exact
      ((analyticAt_id.sub analyticAt_const).cpow analyticAt_const hslit).mul
        (pair_euler_series_analytic kind s hs)
  have hn2 : H 2 ≠ 0 := by
    intro he
    have h := hpow 2 (hsub h2)
    rw [he, zero_pow (by decide : (4 : ℕ) ≠ 0)] at h
    exact pair_regularized_ne_zero hGRH ha hb hc (hsub h2) h.symm
  let k := F 2 / H 2
  have hk₄ : k ^ (4 : ℕ) = 1 := by
    dsimp only [k]
    rw [div_pow, hF₄ 2 h2, ← hpow 2 (hsub h2), div_self (pow_ne_zero _ hn2)]
  let G := fun s ↦ k * H s
  have hG : AnalyticOnNhd ℂ G {s : ℂ | 1 / 2 < s.re} := fun s hs ↦ analyticAt_const.mul (hH s hs)
  have hG₄ (s) (hs : 1 / 2 < s.re) : G s ^ (4 : ℕ) = pairRegularizedProduct a b c s := by
    dsimp only [G]
    rw [mul_pow, hk₄, one_mul, hpow s hs]
  have he : G 2 = F 2 := div_mul_cancel₀ _ hn2
  have hnG : G 2 ≠ 0 := by
    intro hz
    have h := hG₄ 2 (hsub h2)
    rw [hz, zero_pow (by decide : (4 : ℕ) ≠ 0)] at h
    exact pair_regularized_ne_zero hGRH ha hb hc (hsub h2) h.symm
  have hnear : G =ᶠ[nhds (2 : ℂ)] F := by
    apply fourth_root_eventually_eq (hG 2 (hsub h2)).continuousAt (hF 2 h2).continuousAt he hnG
    filter_upwards [hV.mem_nhds h2] with s hs
    exact (hG₄ s (hsub hs)).trans (hF₄ s hs).symm
  exact
    ⟨G, hG, hG₄, fun s hs ↦
      (hG.mono hsub).eqOn_of_preconnected_of_eventuallyEq hF hconv.isPreconnected h2 hnear hs⟩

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

/-- Nonnegative coefficient deficits imply that the complex zeta difference is
bounded by the real difference on the same vertical line. -/
public theorem pair_euler_zeta_deficit_le (kind : ℕ → PairKind) {s : ℂ} (hs : 1 < s.re) :
    let a := fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)
    ‖riemannZeta s - LSeries a s‖ ≤ (riemannZeta (s.re : ℂ)).re - (LSeries a (s.re : ℂ)).re := by
  intro a
  have hσ : 1 < (s.re : ℂ).re := by simpa only [Complex.ofReal_re] using hs
  have h₁ := LSeriesSummable_one_iff.mpr hs
  have h₂ := LSeriesSummable_one_iff.mpr hσ
  rw [← LSeries_one_eq_riemannZeta hs, ← LSeries_one_eq_riemannZeta hσ, ←
    LSeries_sub h₁ (pair_euler_series_summable kind hs), ← Complex.sub_re, ←
    LSeries_sub h₂ (pair_euler_series_summable kind hσ)]
  have hterm (n : ℕ) : ‖LSeries.term (1 - a) s n‖ = (LSeries.term (1 - a) (s.re : ℂ) n).re := by
    by_cases hn : n = 0
    · simp only [hn, LSeries.term_zero, norm_zero, Complex.zero_re]
    let x : ℝ := pairEulerCoeff (fun p ↦ (kind p).coeff) n
    have hx : x ≤ 1 := by
      dsimp only [x]
      exact_mod_cast (pair_euler_global_mem kind n).2
    have hnum : (1 - a) n = Complex.ofReal (1 - x) := by
      simp only [Pi.sub_apply, Pi.one_apply, a, x, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_ratCast]
    have hr : (LSeries.term (1 - a) (s.re : ℂ) n).re = (1 - x) / (n : ℝ) ^ s.re := by
      rw [LSeries.term_of_ne_zero hn, hnum, ← Complex.ofReal_natCast n, ←
        Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hr, LSeries.norm_term_eq, ite_eq_right hn, hnum, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hx)]
  change ‖∑' n : ℕ, LSeries.term (1 - a) s n‖ ≤ (∑' n : ℕ, LSeries.term (1 - a) (s.re : ℂ) n).re
  have habs := (h₁.sub (pair_euler_series_summable kind hs)).norm
  rw [Complex.re_tsum (h₂.sub (pair_euler_series_summable kind hσ))]
  exact (norm_tsum_le_tsum_norm habs).trans_eq (tsum_congr hterm)

/-- Under passage through X, every selected prime at most X contributes its full
geometric factor. This bounds the complex zeta deficit by a finite prime product
at the real part of the same argument. -/
public theorem pair_euler_product_deficit_of_pass {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ}
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (P : Finset Nat.Primes) (hP : ∀ l ∈ P, (l.val : ℝ) ≤ X) {s : ℂ} (hs : 1 < s.re) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    let coeff := fun m ↦ (pairEulerCoeff (fun l ↦ (pairEulerKind (a l) (b l) (c l)).coeff) m : ℂ)
    ‖riemannZeta s - LSeries coeff s‖ ≤
      (riemannZeta (s.re : ℂ)).re - ∏ l ∈ P, (1 - (l.val : ℝ) ^ (-s.re))⁻¹ := by
  intro a b c coeff
  obtain ⟨_, _, _, _, _, _, hsmall⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  let kind := fun l : ℕ ↦ pairEulerKind (a l) (b l) (c l)
  have hsplit (l : Nat.Primes) (hl : l ∈ P) : kind l.val = .split :=
    ite_eq_left (hsmall l.val l.property (hP l hl))
  exact
    (pair_euler_zeta_deficit_le kind hs).trans
      (sub_le_sub_left (pair_euler_split_product_le kind P hsplit hs) _)

/-- In a squarefree product of three factors a prime factor cannot repeat. -/
private theorem pair_factor_ne {n u v w : ℕ} (hsf : Squarefree n) (hu : u.Prime)
    (h : n = u * v * w) : u ≠ v := by
  intro he
  subst v
  exact hu.ne_one (Nat.isUnit_iff.mp (hsf u ⟨w, h⟩))

/-- At a real argument above one, the finite product of tested split factors gives
a fourth-power lower bound for zeta times the three pair-character L-series.
The bound uses the product of the three series at the same argument. -/
public theorem pair_euler_fourth_lower_of_pass {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ}
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (P : Finset Nat.Primes) (hP : ∀ l ∈ P, (l.val : ℝ) ≤ X) {σ : ℝ} (hσ : 1 < σ) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    (∏ l ∈ P, (1 - (l.val : ℝ) ^ (-σ))⁻¹) ^ 4 ≤
      (riemannZeta (σ : ℂ) * LSeries (fun m ↦ a m) (σ : ℂ) * LSeries (fun m ↦ b m) (σ : ℂ) *
          LSeries (fun m ↦ c m) (σ : ℂ)).re := by
  intro a b c
  obtain ⟨_, _, _, _, _, _, hsmall⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  let kind := fun l : ℕ ↦ pairEulerKind (a l) (b l) (c l)
  let F := LSeries (fun m ↦ (pairEulerCoeff (fun l ↦ (kind l).coeff) m : ℂ)) (σ : ℂ)
  have hsplit (l : Nat.Primes) (hl : l ∈ P) : kind l.val = .split :=
    ite_eq_left (hsmall l.val l.property (hP l hl))
  have hlow := pair_euler_split_product_le kind P hsplit hσ
  have hnonneg : 0 ≤ ∏ l ∈ P, (1 - (l.val : ℝ) ^ (-σ))⁻¹ := by
    apply Finset.prod_nonneg
    intro l _
    apply inv_nonneg.mpr
    exact
      sub_nonneg.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr l.property.one_lt)
            (by linarith only [hσ])).le
  have hpow := pow_le_pow_left₀ hnonneg hlow 4
  have hf : F = (F.re : ℂ) := Complex.ext rfl (pair_euler_series_real_nonneg kind hσ).1
  have hpq := pair_factor_ne hu.1 (Fact.out : p.Prime) hprod
  have hpr :=
    pair_factor_ne hu.1 (Fact.out : p.Prime) (show n = p * r * q from hprod.trans (by ac_rfl))
  have hqr :=
    pair_factor_ne hu.1 (Fact.out : q.Prime) (show n = q * r * p from hprod.trans (by ac_rfl))
  have h4 :=
    pair_jacobi_series_fourth (Fact.out : p.Prime) (Fact.out : q.Prime) (Fact.out : r.Prime) hpq hpr
      hqr hp hq hr (s := (σ : ℂ)) (Complex.ofReal_re σ ▸ hσ)
  change F ^ (4 : ℕ) = _ at h4
  rw [← h4, hf, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact hpow

/-- For a passing uniform triple the normalized analytic branch on Re s > 1/2
inherits the finite Euler-product estimate on Re s > 1. The latter is a bound
on the difference from zeta multiplied by the same pole-normalizing factor. -/
public theorem pair_branch_deficit_of_pass {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {X : ℝ}
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (P : Finset Nat.Primes) (hP : ∀ l ∈ P, (l.val : ℝ) ≤ X) :
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    ∃ H : ℂ → ℂ,
      AnalyticOnNhd ℂ H {s : ℂ | 1 / 2 < s.re} ∧
        (∀ s, 1 / 2 < s.re → H s ^ 4 = pairRegularizedProduct a b c s) ∧
        ∀ s : ℂ,
          1 < s.re →
            ‖(s - 1) ^ (1 / 4 : ℂ) * riemannZeta s - H s‖ ≤
              ‖(s - 1) ^ (1 / 4 : ℂ)‖ *
                ((riemannZeta (s.re : ℂ)).re - ∏ l ∈ P, (1 - (l.val : ℝ) ^ (-s.re))⁻¹) := by
  intro a b c
  obtain ⟨_, _, _, ha, hb, hc, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hpq := pair_factor_ne hu.1 (Fact.out : p.Prime) hprod
  have hpr :=
    pair_factor_ne hu.1 (Fact.out : p.Prime) (show n = p * r * q from hprod.trans (by ac_rfl))
  have hqr :=
    pair_factor_ne hu.1 (Fact.out : q.Prime) (show n = q * r * p from hprod.trans (by ac_rfl))
  obtain ⟨H, hH, hpow, he⟩ :=
    pair_jacobi_continues_GRH hGRH (Fact.out : p.Prime) (Fact.out : q.Prime) (Fact.out : r.Prime)
      hpq hpr hqr hp hq hr ha.1 hb.1 hc.1 ha.2.1 hb.2.1 hc.2.1
  refine ⟨H, hH, hpow, fun s hs ↦ ?_⟩
  rw [he s hs, ← mul_sub, norm_mul]
  exact
    mul_le_mul_of_nonneg_left
      (pair_euler_product_deficit_of_pass hn ho hu hprod hp hq hr hpass P hP hs) (norm_nonneg _)

/-- Small-prime triviality removes the character from the smoothed logarithmic sum. -/
private theorem full_log_sum_eq {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x)
    (ht : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → χ p = 1) :
    (LLS.PaperStatements.characterLogLValueSum χ x).re = LLS.PaperStatements.logLValueSum x := by
  have h :=
    AnalyticNumberTheory.Arithmetic.weighted_sum_re_eq_of_full_prime_trivial χ ht
      (Finset.Ioc 0 ⌊x⌋₊)
      (fun n hn ↦ (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le hx))
      (fun n ↦ (1 / ((n : ℝ) * Real.log n)) * (Real.log (x / n) / Real.log x))
  unfold LLS.PaperStatements.characterLogLValueSum LLS.PaperStatements.logLValueSum
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
    sub_zero]
  simpa only [div_eq_mul_inv, one_mul, mul_assoc] using h

/-- At a cutoff x ≥ 100, small-prime triviality forces a large endpoint
L-value for a primitive even character. Retaining the reciprocal sum cancels the
leading conductor contribution in the lower logarithmic explicit formula. -/
private theorem log_L_one_of_full_pass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 4 ≤ q)
    (hp : χ.IsPrimitive) (he : χ.Even)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {x : ℝ} (hx : 100 ≤ x)
    (hsmall : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → χ p = 1) :
    Real.log (Real.log x) + Real.eulerMascheroniConstant -
        (13 / 4 + 31 / 20 * (Real.log q / Real.sqrt x)) / Real.log x ≤
      Real.log ‖χ.LFunction 1‖ := by
  let y := Real.sqrt x
  let l := Real.log x
  let u := 1 / y
  let A := Real.log ((q : ℝ) / Real.pi) / 2
  let γ := Real.eulerMascheroniConstant
  let g := Real.log 2 + γ / 2
  have hx₀ : 0 < x := by linarith only [hx]
  have hx₁ : 1 < x := by linarith only [hx]
  have hy : 10 ≤ y :=
    (Real.le_sqrt (by norm_num only) hx₀.le).mpr
      (by
        norm_num only; exact hx)
  have hy₀ : 0 < y := by linarith only [hy]
  have hy2 : y ^ 2 = x := Real.sq_sqrt hx₀.le
  have h_exp : Real.exp 4 ≤ (100 : ℝ) := by
    calc
      Real.exp 4 = Real.exp 1 ^ (4 : ℕ) := by
        rw [← Real.exp_natCast_mul]; norm_num only [Nat.cast_ofNat]
      _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 4
      _ ≤ _ := by norm_num only
  have hl₄ : 4 ≤ l := (Real.le_log_iff_exp_le hx₀).mpr (h_exp.trans hx)
  have hl : 1 ≤ l := by linarith only [hl₄]
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hu : 0 ≤ u := one_div_nonneg.mpr hy₀.le
  have hu₁ : u ≤ 1 / 10 := (div_le_iff₀ hy₀).mpr (by linarith only [hy])
  have hγ₀ : 0 ≤ γ := by
    dsimp only [γ]; linarith only [Real.one_half_lt_eulerMascheroniConstant]
  have hγ₁ : γ ≤ 3 / 5 := by
    dsimp only [γ]; linarith only [Analysis.eulerMascheroniConstant_le_28861_div_50000]
  have hlog2₀ := Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 2)
  have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := by linarith only [hqR]
  have hA₀ : 0 ≤ A :=
    div_nonneg (Real.log_nonneg ((one_le_div Real.pi_pos).mpr (Real.pi_lt_four.le.trans hqR)))
      (by norm_num only)
  have hA : A ≤ Real.log q / 2 := by
    dsimp only [A]
    rw [Real.log_div hq₀.ne' Real.pi_pos.ne']
    have hpi := Real.log_nonneg (by linarith only [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi)
    linarith only [hpi]
  let R :=
    (1 - 1 / x) * A - (AnalyticNumberTheory.Arithmetic.characterReciprocalWeightedSum x χ).re +
      LLS.PaperStatements.reciprocalCorrection χ x
  have hRcap : R ≤ A - l + 9 / 4 - g := by
    have hR :=
      AnalyticNumberTheory.RiemannZeta.reciprocalMangoldt_ge_pointwise_loss hGRH.riemann hy₀
        (by
          rw [hy2]; linarith only [hx])
    rw [hy2, ← LLS.PaperStatements.reciprocalSum_re_eq_of_full_prime_trivial χ hx₀.le hsmall] at hR
    have hLoss : Analysis.pointwiseReciprocalLoss y ≤ 2 := by
      dsimp only [Analysis.pointwiseReciprocalLoss]
      have hdiv := (div_le_iff₀ hy₀).mpr (by linarith only [hy] : (231 / 5000 : ℝ) ≤ 1 / 10 * y)
      have hneg : 0 ≤ (16033 / 9000 : ℝ) / y ^ 2 := div_nonneg (by norm_num only) (sq_nonneg _)
      linarith only [hdiv, hneg]
    have hCorr := LLS.PaperStatements.reciprocalCorrection_le_even χ he hx
    have hlogx : l = 2 * Real.log y := by
      rw [show l = Real.log (y ^ 2) from congrArg Real.log hy2.symm, Real.log_pow, Nat.cast_ofNat]
    have hd : (l + 1 + γ / 2) / x ≤ 1 / 4 := by
      apply (div_le_iff₀ hx₀).mpr
      have hh := Real.log_le_sub_one_of_pos hy₀
      have hy' := mul_nonneg hy₀.le (show 0 ≤ y - 8 by linarith only [hy])
      nlinarith only [hh, hy', hy2, hlogx, hγ₁]
    have hA' : (1 - 1 / x) * A ≤ A :=
      mul_le_of_le_one_left hA₀ (sub_le_self _ (one_div_nonneg.mpr hx₀.le))
    dsimp only [R, g, γ]
    linarith only [hA', hR, hLoss, hCorr, hd]
  have hD : 0 < (1 - u) ^ 2 := sq_pos_of_pos (by linarith only [hu₁])
  have hc0 : 0 ≤ A - l + 9 / 4 - g := by
    have hm :=
      (LLS.PaperStatements.character_zeroMass_bounds χ ((by decide : 3 ≤ 4).trans hq) hp hGRH hx₁).2
    have hm' : |AnalyticNumberTheory.DirichletL.primitiveBRe χ| ≤ R / (1 - u) ^ 2 := by
      simpa only [R, A, u, y, div_eq_mul_inv, one_mul, mul_comm, mul_assoc] using hm
    exact (mul_nonneg (abs_nonneg _) hD.le).trans (((le_div_iff₀ hD).mp hm').trans hRcap)
  have hf : ((1 - u) ^ 2)⁻¹ ≤ 1 + 12 / 5 * u := by
    rw [← one_div]
    apply (div_le_iff₀ hD).mpr
    nlinarith only [mul_nonneg hu (show 0 ≤ 2 / 5 - 19 / 5 * u by linarith only [hu₁]),
      mul_nonneg hu (sq_nonneg u)]
  let W := (1 / l + 2 / (y * l ^ 2)) / (1 - u) ^ 2
  have hW₀ : 0 ≤ W := by
    exact
      div_nonneg
        (add_nonneg (one_div_nonneg.mpr hl₀.le)
          (div_nonneg (by norm_num only) (mul_nonneg hy₀.le (sq_nonneg _))))
        hD.le
  have hW : W ≤ (1 + 31 / 10 * u) / l := by
    have hnum : 1 / l + 2 / (y * l ^ 2) ≤ (1 + u / 2) / l := by
      have h :=
        div_le_div_of_nonneg_left (by norm_num only : (0 : ℝ) ≤ 2)
          (mul_pos hy₀ (mul_pos (by norm_num only) hl₀ : 0 < 4 * l))
          (mul_le_mul_of_nonneg_left
            (show 4 * l ≤ l ^ 2 by nlinarith only [mul_nonneg hl₀.le (sub_nonneg.mpr hl₄)]) hy₀.le)
      dsimp only [u]
      linarith only [h, show (1 + (1 / y) / 2) / l = 1 / l + 2 / (y * (4 * l)) by ring]
    calc
      _ ≤ ((1 + u / 2) / l) * (1 + 12 / 5 * u) := by
        dsimp only [W]
        rw [div_eq_mul_inv (1 / l + _)]
        exact
          mul_le_mul hnum hf (inv_nonneg.mpr hD.le)
            (div_nonneg (add_nonneg zero_le_one (div_nonneg hu zero_lt_two.le)) hl₀.le)
      _ = ((1 + u / 2) * (1 + 12 / 5 * u)) / l := by ring
      _ ≤ _ :=
        div_le_div_of_nonneg_right
          (by nlinarith only [mul_nonneg hu (show 0 ≤ 1 / 10 - u by linarith only [hu₁])]) hl₀.le
  have hWA : W * R ≤ (A - l + 9 / 4 - g + 31 / 20 * (Real.log q / y)) / l := by
    calc
      _ ≤ ((1 + 31 / 10 * u) / l) * (A - l + 9 / 4 - g) :=
        (mul_le_mul_of_nonneg_left hRcap hW₀).trans (mul_le_mul_of_nonneg_right hW hc0)
      _ = (A - l + 9 / 4 - g + 31 / 10 * (u * (A - l + 9 / 4 - g))) / l := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hl₀.le
        have h := mul_le_mul_of_nonneg_left hA hu
        have hlpos :=
          mul_nonneg hu
            (show 0 ≤ l + g - 9 / 4 by
              dsimp only [g]; linarith only [hl₄, hlog2₀, hγ₀])
        dsimp only [u] at h hlpos ⊢
        simp only [div_eq_mul_inv, one_mul] at h hlpos ⊢
        nlinarith only [h, hlpos]
  have hGamma : LLS.PaperStatements.characterGammaLogTerm χ = A - g := by
    have he' : χ (-1) = 1 := he
    unfold LLS.PaperStatements.characterGammaLogTerm
    rw [ite_eq_left he']
    change A + (-2 * Real.log 2 - γ) / 2 = A - (Real.log 2 + γ / 2)
    ring
  have hZ := AnalyticNumberTheory.RiemannXi.riemannZeroMass_le_one_sixteenth
  have herr₁ : 2 * AnalyticNumberTheory.RiemannXi.riemannZeroMass / (y * l ^ 2) ≤ (1 / 4) / l := by
    have hden :=
      mul_le_mul (show (1 : ℝ) ≤ y by linarith only [hy]) (le_self_pow₀ hl (by decide : 2 ≠ 0))
        hl₀.le hy₀.le
    exact
      (div_le_div_of_nonneg_right (by linarith only [hZ]) (mul_nonneg hy₀.le (sq_nonneg _))).trans
        (div_le_div_of_nonneg_left (by norm_num only : (0 : ℝ) ≤ 1 / 4) hl₀
          (by simpa only [one_mul] using hden))
  have herr₂ : 1 / (3 * x ^ 3 * l ^ 2) ≤ (1 / 4) / l := by
    have hp' : (2 : ℝ) ≤ x ^ 3 :=
      (by linarith only [hx] : 2 ≤ x).trans (le_self_pow₀ hx₁.le (by decide : 3 ≠ 0))
    have hl' := le_self_pow₀ hl (by decide : 2 ≠ 0)
    apply
      (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num only) (pow_pos hx₀ _)) (pow_pos hl₀ _))
          hl₀).mpr
    have hprod := mul_le_mul hp' hl' hl₀.le (pow_nonneg hx₀.le 3)
    nlinarith only [hprod, hl₀.le]
  have hmain := (abs_le.mp (LLS.PaperStatements.abs_logLValueSum_error_le hGRH.riemann hx₁)).1
  have hmain' : Real.log l + γ - 1 - (1 / 2) / l ≤ LLS.PaperStatements.logLValueSum x := by
    have hγ := div_nonneg hγ₀ hl₀.le
    change
      -(_ / (y * l ^ 2) + 1 / (3 * x ^ 3 * l ^ 2)) ≤
        LLS.PaperStatements.logLValueSum x - (Real.log l + γ - 1 + γ / l) at hmain
    linarith only [hmain, herr₁, herr₂, hγ, show (1 / 4) / l + (1 / 4) / l = (1 / 2) / l by ring]
  have hlast : 2 / (x * l ^ 2) ≤ (1 / 2) / l := by
    apply (div_le_div_iff₀ (mul_pos hx₀ (sq_pos_of_pos hl₀)) hl₀).mpr
    nlinarith only [mul_le_mul (show (4 : ℝ) ≤ x by linarith only [hx])
        (le_self_pow₀ hl (by decide : 2 ≠ 0)) hl₀.le hx₀.le]
  have hb :=
    LLS.PaperStatements.reciprocal_le_logLValue χ ((by decide : 3 ≤ 4).trans hq) hp hGRH
      (show 2 ≤ x by linarith only [hx])
  rw [full_log_sum_eq χ hx₀.le hsmall] at hb
  have hterm : (1 / l + 2 / (y * l ^ 2)) * (R / (1 - u) ^ 2) = W * R := by
    dsimp only [W]; ring
  have hxR : (1 / 2) * (1 - 1 / x) * Real.log ((q : ℝ) / Real.pi) = (1 - 1 / x) * A := by
    dsimp only [A]; ring
  rw [hxR] at hb
  change
    LLS.PaperStatements.logLValueSum x + _ / l - (1 / l + 2 / (y * l ^ 2)) * (R / (1 - u) ^ 2) -
        2 / (x * l ^ 2) ≤
      _ at hb
  rw [hterm, hGamma] at hb
  have h :
    (A - g) / l - (A - l + 9 / 4 - g + 31 / 20 * (Real.log q / y)) / l =
      1 - (9 / 4 + 31 / 20 * (Real.log q / y)) / l := by
    rw [← sub_div, div_eq_iff hl₀.ne', sub_mul, div_mul_cancel₀ _ hl₀.ne']
    ring
  change Real.log l + γ - (13 / 4 + 31 / 20 * (Real.log q / y)) / l ≤ _
  have hsum :
    Real.log l + γ - 1 - (1 / 2) / l +
          ((A - g) / l - (A - l + 9 / 4 - g + 31 / 20 * (Real.log q / y)) / l) -
        (1 / 2) / l ≤
      Real.log ‖χ.LFunction 1‖ := by
    linarith only [hb, hmain', hWA, hlast]
  rw [h] at hsum
  convert hsum using 1
  ring

/-- At a quadratic-scale cutoff on a uniform Korselt triple, passage gives a
logarithmic lower bound for the product of its three Jacobi L-values at one.
The conductor contributions cancel by using the same tested range in both sums. -/
public theorem pair_endpoint_lower_coupled {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {c : ℝ} (hx : 100 ≤ c * Real.log n ^ 2)
    (hpass :
      ∀ l : ℕ,
        l.Prime → (l : ℝ) ≤ c * Real.log n ^ 2 → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    let X := c * Real.log n ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    Real.exp
          (3 * Real.eulerMascheroniConstant -
            (39 / 4 + 31 / 10 * (Real.log n / Real.sqrt X)) / Real.log X) *
        Real.log X ^ 3 ≤
      ‖pairRegularizedProduct a b d 1‖ := by
  intro X a b d
  obtain ⟨_, _, _, ha, hb, hd, hsmall⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hpa : 2 ≤ p := (Fact.out : 2 < p).le
  have hqa : 2 ≤ q := (Fact.out : 2 < q).le
  have hra : 2 ≤ r := (Fact.out : 2 < r).le
  have h₁ :=
    log_L_one_of_full_pass a (Nat.mul_le_mul hpa hqa) ha.1 ha.2.2.2 hGRH hx
      (fun l hl hlX ↦ (hsmall l hl hlX).1)
  have h₂ :=
    log_L_one_of_full_pass b (Nat.mul_le_mul hpa hra) hb.1 hb.2.2.2 hGRH hx
      (fun l hl hlX ↦ (hsmall l hl hlX).2.1)
  have h₃ :=
    log_L_one_of_full_pass d (Nat.mul_le_mul hqa hra) hd.1 hd.2.2.2 hGRH hx
      (fun l hl hlX ↦ (hsmall l hl hlX).2.2)
  have hne {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) : 0 < ‖χ.LFunction 1‖ :=
    norm_pos_iff.mpr
      (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by norm_num only [Complex.one_re]))
  let l := Real.log X
  let y := Real.sqrt X
  let C := 39 / 4 + 31 / 10 * (Real.log n / y)
  let E := 3 * Real.eulerMascheroniConstant - C / l
  have hl : 0 < l :=
    Real.log_pos
      (by
        dsimp only [X]; linarith only [hx])
  have hC :
    (13 / 4 + 31 / 20 * (Real.log (p * q : ℕ) / y)) / l +
        (13 / 4 + 31 / 20 * (Real.log (p * r : ℕ) / y)) / l +
        (13 / 4 + 31 / 20 * (Real.log (q * r : ℕ) / y)) / l =
      C / l := by
    dsimp only [C]
    linear_combination (31 / 20 / y / l) * pair_level_log_sum hprod
  have hsum :
    E + (3 : ℕ) * Real.log l ≤ Real.log (‖a.LFunction 1‖ * ‖b.LFunction 1‖ * ‖d.LFunction 1‖) := by
    rw [Real.log_mul (mul_pos (hne a ha.2.1) (hne b hb.2.1)).ne' (hne d hd.2.1).ne',
      Real.log_mul (hne a ha.2.1).ne' (hne b hb.2.1).ne']
    change _ + (3 : ℝ) * Real.log l ≤ _
    dsimp only [E]
    linarith only [h₁, h₂, h₃, hC]
  have h := Real.exp_le_exp.mpr hsum
  rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hl,
    Real.exp_log (mul_pos (mul_pos (hne a ha.2.1) (hne b hb.2.1)) (hne d hd.2.1))] at h
  simpa only [E, C, l, y, pairRegularizedProduct, Function.update_self, one_mul, norm_mul] using h

/-- A uniform version of the coupled endpoint estimate at coefficient at least one ninth. -/
public theorem pair_endpoint_lower_sharp {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {c : ℝ} (hc : 1 / 9 ≤ c) (hx : 100 ≤ c * Real.log n ^ 2)
    (hpass :
      ∀ l : ℕ,
        l.Prime → (l : ℝ) ≤ c * Real.log n ^ 2 → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    let X := c * Real.log n ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    Real.exp (3 * Real.eulerMascheroniConstant - 30 / Real.log X) * Real.log X ^ 3 ≤
      ‖pairRegularizedProduct a b d 1‖ := by
  intro X a b d
  have hX : 0 < X := by
    dsimp only [X]; linarith only [hx]
  have hL : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn.le)
  have hsq : (Real.log n / 3) ^ 2 ≤ X := by
    dsimp only [X]
    nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.log n))]
  have hnx : Real.log n ≤ 3 * Real.sqrt X := by
    have h := (Real.le_sqrt (div_nonneg hL (by norm_num only)) hX.le).mpr hsq
    linarith only [h]
  have hratio := (div_le_iff₀ (Real.sqrt_pos.mpr hX)).mpr hnx
  have hl : 0 < Real.log X :=
    Real.log_pos
      (by
        dsimp only [X]; linarith only [hx])
  have hconst : 39 / 4 + 31 / 10 * (Real.log n / Real.sqrt X) ≤ (30 : ℝ) := by
    linarith only [hratio]
  have he :=
    Real.exp_le_exp.mpr
      (sub_le_sub_left (div_le_div_of_nonneg_right hconst hl.le) (3 * Real.eulerMascheroniConstant))
  exact
    (mul_le_mul_of_nonneg_right he (pow_nonneg hl.le _)).trans
      (pair_endpoint_lower_coupled hGRH hn ho hu hprod hp hq hr hx hpass)

/-- A weaker endpoint bound with the original constant 66. -/
public theorem pair_endpoint_lower_of_pass {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {c : ℝ} (hc : 1 / 9 ≤ c) (hx : 100 ≤ c * Real.log n ^ 2)
    (hpass :
      ∀ l : ℕ,
        l.Prime → (l : ℝ) ≤ c * Real.log n ^ 2 → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    let X := c * Real.log n ^ 2
    let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
    let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
    Real.exp (3 * Real.eulerMascheroniConstant - 66 / Real.log X) * Real.log X ^ 3 ≤
      ‖pairRegularizedProduct a b d 1‖ := by
  intro X a b d
  have hlog : 0 < Real.log X :=
    Real.log_pos
      (by
        dsimp only [X]; linarith only [hx])
  have h :=
    Real.exp_le_exp.mpr
      (show
        3 * Real.eulerMascheroniConstant - 66 / Real.log X ≤
          3 * Real.eulerMascheroniConstant - 30 / Real.log X
        by
        linarith only [div_nonneg (by norm_num only : (0 : ℝ) ≤ 36) hlog.le,
          show (36 : ℝ) / Real.log X = 66 / Real.log X - 30 / Real.log X by ring])
  exact
    (mul_le_mul_of_nonneg_right h (pow_nonneg hlog.le _)).trans
      (pair_endpoint_lower_sharp hGRH hn ho hu hprod hp hq hr hc hx hpass)

/-- Under GRH, passage at the quadratic cutoff forces the pole-removed Euler
product to stay large throughout a disk about one. The squared radius times the
ambient log modulus controls the multiplicative loss from the endpoint. -/
public theorem pair_disk_lower_of_pass
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ A : ℝ,
      0 < A ∧
        ∀ {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
          [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (_hn : 1 < n) (_ho : Odd n)
          (_hu : UniformKorseltTriple n) (_hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
          (hr : Odd r) {c : ℝ},
          100 ≤ c * Real.log n ^ 2 →
            (∀ l : ℕ,
                l.Prime →
                  (l : ℝ) ≤ c * Real.log n ^ 2 → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
              ∀ δ : ℝ,
                0 < δ →
                  δ ≤ 1 / 4 →
                    δ ^ 2 * (2 * Real.log n) ≤ 1 →
                      ∀ s ∈ Metric.closedBall 1 δ,
                        let X := c * Real.log n ^ 2
                        let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
                        let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
                        let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
                        Real.exp
                              (3 * Real.eulerMascheroniConstant -
                                (39 / 4 + 31 / 10 * (Real.log n / Real.sqrt X)) / Real.log X) *
                            Real.log X ^ 3 ≤
                          A * ‖pairRegularizedProduct a b d s‖ := by
  obtain ⟨C, hC, hvar⟩ := pair_root_log_norm_radius hGRH
  refine ⟨Real.exp (2 * C) ^ 4, pow_pos (Real.exp_pos _) _, ?_⟩
  intro n p q r _ _ _ _ _ _ _ _ _ _ hn ho hu hprod hp hq hr c hx hpass δ hδ hδ₁ hsize s hs X a b d
  obtain ⟨h₁, h₂, h₃, ha, hb, hd, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  obtain ⟨H, hH, hpow⟩ := pair_regularized_root_GRH hGRH ha.1 hb.1 hd.1 ha.2.1 hb.2.1 hd.2.1
  have hs₁ := (pair_disk_bounds (Metric.closedBall_subset_closedBall hδ₁ hs)).1
  have hhalf : 1 / 2 < s.re := by linarith only [hs₁]
  have hone : (1 / 2 : ℝ) < (1 : ℂ).re := by norm_num only [Complex.one_re]
  have hpos {z : ℂ} (hz : 1 / 2 < z.re) : 0 < ‖H z‖ := by
    refine norm_pos_iff.mpr fun he ↦ ?_
    have h := hpow z hz
    rw [he, zero_pow (by decide : (4 : ℕ) ≠ 0)] at h
    exact pair_regularized_ne_zero hGRH ha.1 hb.1 hd.1 hz h.symm
  have hv := hvar h₁ h₂ h₃ a b d ha.1 hb.1 hd.1 ha.2.1 hb.2.1 hd.2.1 H hH hpow δ hδ hδ₁ s hs
  rw [abs_sub_comm, pair_level_log_sum hprod] at hv
  have hdiff := (le_abs_self _).trans hv
  have hlog : Real.log ‖H 1‖ ≤ 2 * C + Real.log ‖H s‖ := by
    nlinarith only [hdiff, mul_le_mul_of_nonneg_left hsize hC.le]
  have hrw := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (hpos hone), Real.exp_add, Real.exp_log (hpos hhalf)] at hrw
  have h4 := pow_le_pow_left₀ (norm_nonneg _) hrw 4
  rw [mul_pow, ← norm_pow, ← norm_pow, hpow 1 hone, hpow s hhalf] at h4
  exact (pair_endpoint_lower_coupled hGRH hn ho hu hprod hp hq hr hx hpass).trans h4

/-- A radius depending only on the ambient modulus fits inside the quarter disk
and satisfies the pair-conductor budget. -/
private theorem pair_radius_budget {n : ℕ} (hn : 1 < n) :
    let δ := 1 / Real.sqrt (16 + 2 * Real.log n)
    0 < δ ∧ δ ≤ 1 / 4 ∧ δ ^ 2 * (2 * Real.log n) ≤ 1 := by
  dsimp only
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn.le)
  have hbase : (16 : ℝ) ≤ 16 + 2 * Real.log n := by linarith only [hl]
  have hroot : 4 ≤ Real.sqrt (16 + 2 * Real.log n) := by
    calc
      4 = Real.sqrt 16 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num only, Real.sqrt_sq (by norm_num only)]
      _ ≤ _ := Real.sqrt_le_sqrt hbase
  have hpos : 0 < Real.sqrt (16 + 2 * Real.log n) := by linarith only [hroot]
  refine ⟨one_div_pos.mpr hpos, one_div_le_one_div_of_le (by norm_num only) hroot, ?_⟩
  rw [div_pow, one_pow, Real.sq_sqrt (by linarith only [hbase]), div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ (by linarith only [hbase])).mpr
  linarith only

/-- Under GRH and passage at the quadratic cutoff, the reciprocal of the
pole-removed product is uniformly bounded on a disk of radius
`1 / √(16 + 2 * log n)` after multiplication by the endpoint lower factor. -/
public theorem pair_reciprocal_disk_of_pass
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ A : ℝ,
      0 < A ∧
        ∀ {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
          [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (_hn : 1 < n) (_ho : Odd n)
          (_hu : UniformKorseltTriple n) (_hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
          (hr : Odd r) {c : ℝ},
          100 ≤ c * Real.log n ^ 2 →
            (∀ l : ℕ,
                l.Prime →
                  (l : ℝ) ≤ c * Real.log n ^ 2 → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
              ∀ s ∈ Metric.closedBall 1 (1 / Real.sqrt (16 + 2 * Real.log n)),
                let X := c * Real.log n ^ 2
                let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
                let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
                let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
                (Real.exp
                        (3 * Real.eulerMascheroniConstant -
                          (39 / 4 + 31 / 10 * (Real.log n / Real.sqrt X)) / Real.log X) *
                      Real.log X ^ 3) *
                    ‖(pairRegularizedProduct a b d s)⁻¹‖ ≤
                  A := by
  obtain ⟨A, hA, hbound⟩ := pair_disk_lower_of_pass hGRH
  refine ⟨A, hA, ?_⟩
  intro n p q r _ _ _ _ _ _ _ _ _ _ hn ho hu hprod hp hq hr c hx hpass s hs X a b d
  obtain ⟨hδ, hquarter, hbudget⟩ := pair_radius_budget hn
  have h := hbound hn ho hu hprod hp hq hr hx hpass _ hδ hquarter hbudget s hs
  have hX : 0 < Real.log X :=
    Real.log_pos
      (by
        dsimp only [X]; linarith only [hx])
  have hp₀ :
    0 <
      Real.exp
          (3 * Real.eulerMascheroniConstant -
            (39 / 4 + 31 / 10 * (Real.log n / Real.sqrt X)) / Real.log X) *
        Real.log X ^ 3 :=
    mul_pos (Real.exp_pos _) (pow_pos hX _)
  have hne : ‖pairRegularizedProduct a b d s‖ ≠ 0 := by
    intro hz
    change _ ≤ A * ‖pairRegularizedProduct a b d s‖ at h
    rw [hz, mul_zero] at h
    exact hp₀.not_ge h
  rw [norm_inv]
  exact
    (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (norm_nonneg _))).trans_eq
      (by rw [mul_assoc, mul_inv_cancel₀ hne, mul_one])

/-- Cauchy's estimate bounds every derivative at one of the reciprocal
pole-removed product. Passage at the quadratic cutoff supplies the boundary
bound, and the radius depends only on the ambient modulus. -/
public theorem pair_reciprocal_deriv_of_pass
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ A : ℝ,
      0 < A ∧
        ∀ {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
          [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (_hn : 1 < n) (_ho : Odd n)
          (_hu : UniformKorseltTriple n) (_hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
          (hr : Odd r) {c : ℝ},
          100 ≤ c * Real.log n ^ 2 →
            (∀ l : ℕ,
                l.Prime →
                  (l : ℝ) ≤ c * Real.log n ^ 2 → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
              ∀ k : ℕ,
                let X := c * Real.log n ^ 2
                let δ := 1 / Real.sqrt (16 + 2 * Real.log n)
                let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
                let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
                let d := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
                let B :=
                  Real.exp
                      (3 * Real.eulerMascheroniConstant -
                        (39 / 4 + 31 / 10 * (Real.log n / Real.sqrt X)) / Real.log X) *
                    Real.log X ^ 3
                ‖iteratedDeriv k (fun s ↦ (pairRegularizedProduct a b d s)⁻¹) 1‖ ≤
                  k.factorial * (A / B) / δ ^ k := by
  obtain ⟨A, hA, hrec⟩ := pair_reciprocal_disk_of_pass hGRH
  refine ⟨A, hA, ?_⟩
  intro n p q r _ _ _ _ _ _ _ _ _ _ hn ho hu hprod hp hq hr c hx hpass k X δ a b d B
  obtain ⟨hδ, hquarter, _⟩ := pair_radius_budget hn
  obtain ⟨_, _, _, ha, hb, hd, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hB : 0 < B := by
    have hX : 0 < Real.log X :=
      Real.log_pos
        (by
          dsimp only [X]; linarith only [hx])
    exact mul_pos (Real.exp_pos _) (pow_pos hX _)
  have ha' : DiffContOnCl ℂ (fun s ↦ (pairRegularizedProduct a b d s)⁻¹) (Metric.ball 1 δ) := by
    apply DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall 1 δ) _ (fun _ h ↦ h)
    intro s hs
    have hhalf := (pair_disk_bounds (Metric.closedBall_subset_closedBall hquarter hs)).1
    exact
      ((pair_regularized_analytic ha.2.1 hb.2.1 hd.2.1 s).inv
          (pair_regularized_ne_zero hGRH ha.1 hb.1 hd.1
            hhalf)).differentiableAt.differentiableWithinAt
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hδ ha'
  intro s hs
  apply (le_div_iff₀ hB).mpr
  rw [mul_comm]
  exact hrec hn ho hu hprod hp hq hr hx hpass s (Metric.sphere_subset_closedBall hs)

/-- Transfer the tested-prime Euler product at 1+r to the pole-normalized value at one.
Under GRH the transfer has an absolute multiplicative cost when r² times the sum
of conductor logarithms is at most one. -/
public theorem pair_branch_at_one_ge_product
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ A : ℝ,
      0 < A ∧
        ∀ {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
          [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (_hn : 1 < n) (_ho : Odd n)
          (_hu : UniformKorseltTriple n) (_hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
          (hr : Odd r) {X : ℝ},
          (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
            ∀ (P : Finset Nat.Primes),
              (∀ l ∈ P, (l.val : ℝ) ≤ X) →
                ∀ δ : ℝ,
                  0 < δ →
                    δ ≤ 1 / 4 →
                      δ ^ 2 * (Real.log (p * q : ℕ) + Real.log (p * r : ℕ) + Real.log (q * r : ℕ)) ≤
                          1 →
                        let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
                        let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
                        let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
                        (δ ^ (1 / 4 : ℝ) * ∏ l ∈ P, (1 - (l.val : ℝ) ^ (-(1 + δ)))⁻¹) ^ 4 ≤
                          A * ‖pairRegularizedProduct a b c 1‖ := by
  obtain ⟨C, hC, hvar⟩ := pair_root_log_norm_radius hGRH
  refine ⟨Real.exp (8 * C), Real.exp_pos _, ?_⟩
  intro n p q r _ _ _ _ _ _ _ _ _ _ hn ho hu hprod hp hq hr X hpass P hP δ hδ hδ₁ hsize a b c
  obtain ⟨hu₂, hv₂, hw₂, ha, hb, hc, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  obtain ⟨H, hH, hpow, _⟩ := pair_branch_deficit_of_pass hGRH hn ho hu hprod hp hq hr hpass P hP
  let t : ℂ := ((1 + δ : ℝ) : ℂ)
  have ht : 1 < t.re := by
    rw [Complex.ofReal_re]; linarith only [hδ]
  have ht' := (by norm_num only : (1 / 2 : ℝ) < 1).trans ht
  have htδ : t ∈ Metric.closedBall 1 δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ.le, le_refl]
  have hnH {s : ℂ} (hs : 1 / 2 < s.re) : H s ≠ 0 := by
    intro hz
    have he := hpow s hs
    rw [hz, zero_pow (by decide : (4 : ℕ) ≠ 0)] at he
    exact pair_regularized_ne_zero hGRH ha.1 hb.1 hc.1 hs he.symm
  have hv := hvar hu₂ hv₂ hw₂ a b c ha.1 hb.1 hc.1 ha.2.1 hb.2.1 hc.2.1 H hH hpow δ hδ hδ₁ t htδ
  have hdiff : Real.log ‖H t‖ - Real.log ‖H 1‖ ≤ 2 * C := by
    have h := (le_abs_self _).trans hv
    nlinarith only [h, mul_le_mul_of_nonneg_left hsize hC.le]
  have hnorm : ‖H t‖ ≤ Real.exp (2 * C) * ‖H 1‖ := by
    have h :=
      Real.exp_le_exp.mpr (show Real.log ‖H t‖ ≤ 2 * C + Real.log ‖H 1‖ by linarith only [hdiff])
    rw [Real.exp_log (norm_pos_iff.mpr (hnH ht')), Real.exp_add,
      Real.exp_log (norm_pos_iff.mpr (hnH (by norm_num only [Complex.one_re])))] at h
    exact h
  have h4 := pow_le_pow_left₀ (norm_nonneg _) hnorm 4
  rw [mul_pow, ← Real.exp_natCast_mul, ← norm_pow, ← norm_pow, hpow t ht',
    hpow 1 (by norm_num only [Complex.one_re])] at h4
  have hl :=
    pair_euler_fourth_lower_of_pass hn ho hu hprod hp hq hr hpass P hP
      (show 1 < 1 + δ by linarith only [hδ])
  have ht₁ : t ≠ 1 := fun he ↦ ht.ne' (he ▸ Complex.one_re)
  have htn : ‖t - 1‖ = δ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have hl' :
    (∏ l ∈ P, (1 - (l.val : ℝ) ^ (-(1 + δ)))⁻¹) ^ 4 ≤
      ‖riemannZeta t * a.LFunction t * b.LFunction t * c.LFunction t‖ := by
    rw [a.LFunction_eq_LSeries ht, b.LFunction_eq_LSeries ht, c.LFunction_eq_LSeries ht]
    exact hl.trans (Complex.re_le_norm _)
  rw [pairRegularizedProduct, Function.update_of_ne ht₁] at h4
  have he :
    (t - 1) * riemannZeta t * a.LFunction t * b.LFunction t * c.LFunction t =
      (t - 1) * (riemannZeta t * a.LFunction t * b.LFunction t * c.LFunction t) := by
    ring
  rw [he, norm_mul, htn] at h4
  rw [mul_pow, ← Real.rpow_natCast (δ ^ (1 / 4 : ℝ)), ← Real.rpow_mul hδ.le]
  norm_num only [Nat.cast_ofNat, show (1 / 4 : ℝ) * 4 = 1 by norm_num only, Real.rpow_one]
  exact
    (mul_le_mul_of_nonneg_left hl' hδ.le).trans
      (h4.trans_eq
        (by
          rw [show ((4 : ℕ) : ℝ) * (2 * C) = 8 * C by
              norm_num only [Nat.cast_ofNat]; ring]))

/-- When the coefficients through `N` are one, the difference from zeta is
bounded by its absolute tail throughout the half-plane `Re s > 1`. -/
public theorem pair_euler_zeta_tail (kind : ℕ → PairKind) {s : ℂ} (hs : 1 < s.re) {N : ℕ}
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

/-- The norm of a Dirichlet term in the difference from zeta is the coefficient
deficit times the inverse real power of the index. -/
private theorem pair_euler_deficit_term (kind : ℕ → PairKind) (s : ℂ) {m : ℕ} (hm : m ≠ 0) :
    ‖LSeries.term (1 - fun j ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) j : ℂ)) s m‖ =
      (1 - (pairEulerCoeff (fun p ↦ (kind p).coeff) m : ℝ)) * ((m : ℝ) ^ s.re)⁻¹ := by
  have h : (pairEulerCoeff (fun p ↦ (kind p).coeff) m : ℝ) ≤ 1 := by
    exact_mod_cast (pair_euler_global_mem kind m).2
  rw [LSeries.norm_term_eq, ite_eq_right hm, Pi.sub_apply, Pi.one_apply, ← Complex.ofReal_ratCast, ←
    Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr h), div_eq_mul_inv]

/-- Bound the zeta difference by the actual coefficient deficit through `N`
and the full absolute tail past `N`. -/
public theorem pair_euler_zeta_prefix (kind : ℕ → PairKind) {s : ℂ} (hs : 1 < s.re) (N : ℕ) :
    ‖riemannZeta s - LSeries (fun n ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) n : ℂ)) s‖ ≤
      (∑ m ∈ Finset.Icc 1 N,
          (1 - (pairEulerCoeff (fun p ↦ (kind p).coeff) m : ℝ)) * ((m : ℝ) ^ s.re)⁻¹) +
        ∑' m : ℕ, if N < m then ((m : ℝ) ^ s.re)⁻¹ else 0 := by
  let a := fun m ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) m : ℂ)
  let f := fun m ↦ ‖LSeries.term (1 - a) s m‖
  let g := (↑(Finset.Icc 1 N) : Set ℕ).indicator f
  let t := (Set.Ioi N).indicator (fun m ↦ ‖LSeries.term 1 s m‖)
  have h₁ := LSeriesSummable_one_iff.mpr hs
  have hf : Summable f := (h₁.sub (pair_euler_series_summable kind hs)).norm
  have ht : Summable t := h₁.norm.indicator _
  have ht_eq (m : ℕ) : t m = if N < m then ((m : ℝ) ^ s.re)⁻¹ else 0 := by
    dsimp only [t]
    by_cases h : N < m
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h), ite_eq_left h, LSeries.norm_term_eq,
        ite_eq_right (Nat.ne_zero_of_lt h)]
      simp only [Pi.one_apply, norm_one, one_div]
    · rw [Set.indicator_of_notMem (fun hm ↦ h (Set.mem_Ioi.mp hm)), ite_eq_right h]
  have hbound (m : ℕ) : f m ≤ (g + t) m := by
    rw [Pi.add_apply, ht_eq]
    by_cases hm : m = 0
    · subst m
      have hzero : 0 ∉ (↑(Finset.Icc 1 N) : Set ℕ) := fun h ↦
        Nat.not_succ_le_zero 0 (Finset.mem_Icc.mp h).1
      dsimp only [f, g]
      rw [Set.indicator_of_notMem hzero, ite_eq_right (Nat.not_lt_zero N), add_zero,
        LSeries.term_zero, norm_zero]
    have hpos := Nat.pos_of_ne_zero hm
    dsimp only [g]
    by_cases hN : m ≤ N
    · rw [Set.indicator_of_mem
          (show m ∈ (↑(Finset.Icc 1 N) : Set ℕ) from Finset.mem_Icc.mpr ⟨hpos, hN⟩),
        ite_eq_right (not_lt.mpr hN), add_zero]
    · have hmem : m ∉ (↑(Finset.Icc 1 N) : Set ℕ) := fun h ↦ hN (Finset.mem_Icc.mp h).2
      rw [Set.indicator_of_notMem hmem, ite_eq_left (lt_of_not_ge hN), zero_add]
      dsimp only [f, a]
      rw [pair_euler_deficit_term kind s hm]
      have hn : (0 : ℝ) ≤ (pairEulerCoeff (fun p ↦ (kind p).coeff) m : ℝ) :=
        Rat.cast_nonneg.mpr (pair_euler_global_mem kind m).1
      exact
        mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (sub_le_self _ hn)
  have hg_eq :
    ∑' m, g m =
      ∑ m ∈ Finset.Icc 1 N,
        (1 - (pairEulerCoeff (fun p ↦ (kind p).coeff) m : ℝ)) * ((m : ℝ) ^ s.re)⁻¹ := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun m hm ↦ Set.indicator_of_notMem hm _)]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Set.indicator_of_mem (show m ∈ (↑(Finset.Icc 1 N) : Set ℕ) from hm)]
    exact pair_euler_deficit_term kind s (Nat.ne_zero_of_lt (Finset.mem_Icc.mp hm).1)
  have hg : Summable g := hf.indicator _
  have hle := hf.tsum_le_tsum hbound (hg.add ht)
  simp only [Pi.add_apply] at hle
  rw [hg.tsum_add ht, hg_eq, tsum_congr ht_eq] at hle
  rw [← LSeries_one_eq_riemannZeta hs, ← LSeries_sub h₁ (pair_euler_series_summable kind hs)]
  exact (norm_tsum_le_tsum_norm hf).trans hle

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

/-- In the half-plane of absolute convergence, the first term and the
integral bound for the remaining terms control the zeta norm. -/
public theorem zeta_norm_le_one_add_pole {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hsum := (LSeriesSummable_one_iff.mpr hs).norm
  let f := fun m : ℕ ↦ ‖LSeries.term 1 s m‖
  let t := (Set.Ioi (1 : ℕ)).indicator f
  have ht : Summable t := hsum.indicator _
  have hte (m : ℕ) : t m = if 1 < m then ((m : ℝ) ^ s.re)⁻¹ else 0 := by
    dsimp only [t]
    by_cases hm : 1 < m
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hm), ite_eq_left hm]
      have hm₀ := Nat.ne_zero_of_lt (Nat.zero_lt_one.trans hm)
      simp only [f, LSeries.norm_term_eq, ite_eq_right hm₀, Pi.one_apply, norm_one, one_div]
    · rw [Set.indicator_of_notMem hm, ite_eq_right hm]
  have he (m : ℕ) : f m = (if m = 1 then (1 : ℝ) else 0) + t m := by
    rcases Nat.lt_trichotomy m 1 with hm | rfl | hm
    · have h₀ : m = 0 := Nat.lt_one_iff.mp hm
      subst m
      simp only [f, LSeries.term_zero, norm_zero, hte, Nat.zero_ne_one, ite_false, Nat.not_lt_zero,
        add_zero]
    · simp only [f, LSeries.norm_term_eq, hte, Nat.one_ne_zero, ite_false, Nat.cast_one,
        Pi.one_apply, norm_one, Real.one_rpow, div_one, ite_true, lt_self_iff_false, add_zero]
    · rw [hte, ite_eq_left hm, ite_eq_right hm.ne']
      have hm₀ := Nat.ne_zero_of_lt (Nat.zero_lt_one.trans hm)
      simp only [f, LSeries.norm_term_eq, ite_eq_right hm₀, Pi.one_apply, norm_one, one_div,
        zero_add]
  rw [← LSeries_one_eq_riemannZeta hs, LSeries]
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  change (∑' m, f m) ≤ _
  simp only [he]
  rw [(hasSum_ite_eq 1 (1 : ℝ)).summable.tsum_add ht, tsum_ite_eq, tsum_congr hte]
  have h := zeta_tail_rpow_le (N := 1) Nat.one_pos hs
  simp only [Nat.cast_one, Real.one_rpow] at h
  linarith only [h]

/-- In any unramified integer window, the coefficient deficit is
supported on multiples of inert primes beyond the cutoff. This upper
bound allows an integer to have several such prime factors. -/
public theorem pair_euler_prefix_deficit_le (kind : ℕ → PairKind) (X : ℝ) (N : ℕ) (w : ℕ → ℝ)
    (hsmall : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → kind p = .split)
    (hunram : ∀ p : ℕ, p.Prime → p ≤ N → kind p = .split ∨ kind p = .inert) (hw : ∀ m, 0 ≤ w m) : by
    classical
      exact
      (∑ m ∈ Finset.Icc 1 N, (1 - (pairEulerCoeff (fun p ↦ (kind p).coeff) m : ℝ)) * w m) ≤
        ∑
          m ∈
            (Finset.Icc 1 N).filter
              (fun m ↦ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ X < (p : ℝ) ∧ kind p = .inert),
          w m := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro m hm
  have hm₀ : 0 < m := (Finset.mem_Icc.mp hm).1
  have hmN := (Finset.mem_Icc.mp hm).2
  by_cases he : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ X < (p : ℝ) ∧ kind p = .inert
  · rw [ite_eq_left he]
    exact
      mul_le_of_le_one_left (hw m)
        (sub_le_self _ (Rat.cast_nonneg.mpr (pair_euler_global_mem kind m).1))
  · rw [ite_eq_right he]
    have hc : pairEulerCoeff (fun p ↦ (kind p).coeff) m = 1 := by
      apply pair_euler_coeff_eq_one
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      have hs : kind p = .split := by
        by_cases hpx : (p : ℝ) ≤ X
        · exact hsmall p hprime hpx
        · exact
            (hunram p hprime ((Nat.le_of_dvd hm₀ hd).trans hmN)).resolve_right
              (fun hi ↦ he ⟨p, hprime, hd, lt_of_not_ge hpx, hi⟩)
      rw [hs, PairKind.coeff]
    rw [hc, Rat.cast_one, sub_self, zero_mul]

/-- The union of multiples can be bounded by summing over inert primes,
even when the sets of multiples overlap. -/
private theorem inert_multiples_sum_le (kind : ℕ → PairKind) (X : ℝ) (N : ℕ) (w : ℕ → ℝ)
    (hw : ∀ m, 0 ≤ w m) : by
    classical
      exact
      (∑
          m ∈
            (Finset.Icc 1 N).filter
              (fun m ↦ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ X < (p : ℝ) ∧ kind p = .inert),
          w m) ≤
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ) ∧ kind p = .inert),
          ∑ k ∈ Finset.Icc 1 (N / p), w (p * k) := by
  classical
  let P := (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ) ∧ kind p = .inert)
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ P, if p ∣ m then w m else 0 := by
      apply Finset.sum_le_sum
      intro m hm
      have hnonneg (q : ℕ) : 0 ≤ if q ∣ m then w m else 0 := by
        split
        · exact hw m
        · exact le_rfl
      split
      · rename_i he
        obtain ⟨p, hp, hd, hX, hi⟩ := he
        have hpN := (Nat.le_of_dvd (Finset.mem_Icc.mp hm).1 hd).trans (Finset.mem_Icc.mp hm).2
        have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpN⟩, hp, hX, hi⟩
        have h :=
          Finset.single_le_sum (f := fun q ↦ if q ∣ m then w m else 0) (fun q _ ↦ hnonneg q) hpP
        simpa only [ite_eq_left hd] using h
      · exact Finset.sum_nonneg fun p _ ↦ hnonneg p
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      have hpp := (Finset.mem_filter.mp hp).2.1
      have he : (Finset.Icc 1 N).filter (p ∣ ·) = (Finset.Icc 1 (N / p)).image (p * ·) := by
        ext m
        rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hm₀, hmN⟩, ⟨k, rfl⟩⟩
          refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · exact Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_zero_of_lt hm₀))
          · exact (Nat.le_div_iff_mul_le hpp.pos).mpr (by simpa only [Nat.mul_comm] using hmN)
        · rintro ⟨k, hk, rfl⟩
          obtain ⟨hk₀, hkN⟩ := Finset.mem_Icc.mp hk
          have hpk : p * k ≤ N := by
            simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hpp.pos).mp hkN
          exact ⟨⟨Nat.mul_pos hpp.pos hk₀, hpk⟩, dvd_mul_right p k⟩
      rw [← Finset.sum_filter, he]
      exact Finset.sum_image fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hpp.pos h

/-- The zeta error on an arbitrary unramified window is bounded by
the inverse Dirichlet weights of integers with a large inert divisor,
plus the usual integral tail. -/
public theorem pair_euler_zeta_unram_window (kind : ℕ → PairKind) (X : ℝ) {N : ℕ} (hN : 0 < N)
    {s : ℂ} (hs : 1 < s.re) (hsmall : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → kind p = .split)
    (hunram : ∀ p : ℕ, p.Prime → p ≤ N → kind p = .split ∨ kind p = .inert) : by
    classical
      exact
      ‖riemannZeta s - LSeries (fun m ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) m : ℂ)) s‖ ≤
        (∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ) ∧ kind p = .inert),
            ((p : ℝ) ^ s.re)⁻¹ * ∑ k ∈ Finset.Icc 1 (N / p), ((k : ℝ) ^ s.re)⁻¹) +
          (N : ℝ) ^ (1 - s.re) / (s.re - 1) := by
  classical
  refine (pair_euler_zeta_prefix kind hs N).trans (add_le_add ?_ (zeta_tail_rpow_le hN hs))
  let w := fun m : ℕ ↦ ((m : ℝ) ^ s.re)⁻¹
  have hw (m : ℕ) : 0 ≤ w m := inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  refine
    ((pair_euler_prefix_deficit_le kind X N w hsmall hunram hw).trans
          (inert_multiples_sum_le kind X N w hw)).trans_eq
      ?_
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [w, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg k), mul_inv]

/-- In the squared cutoff window, only multiples of large inert primes
contribute to the finite part of the zeta error. The remaining absolute
tail is bounded by its integral in the half-plane of convergence. -/
public theorem pair_euler_zeta_window (kind : ℕ → PairKind) {X : ℝ} {N : ℕ} (hX : 0 ≤ X)
    (hN₀ : 0 < N) (hN : (N : ℝ) ≤ X ^ 2) (hsplit : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → kind l = .split)
    (hu : ∀ l : ℕ, l.Prime → l ≤ N → kind l = .split ∨ kind l = .inert) {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s - LSeries (fun m ↦ (pairEulerCoeff (fun p ↦ (kind p).coeff) m : ℂ)) s‖ ≤
      (by
        classical
          exact
          (∑
              m ∈
                (Finset.Icc 1 N).filter
                  (fun m ↦ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ X < (p : ℝ) ∧ kind p = .inert),
              ((m : ℝ) ^ s.re)⁻¹) +
            (N : ℝ) ^ (1 - s.re) / (s.re - 1)) := by
  have h := pair_euler_zeta_prefix kind hs N
  rw [pair_euler_window_deficit kind hX hN (fun m ↦ ((m : ℝ) ^ s.re)⁻¹) hsplit hu] at h
  exact h.trans (add_le_add_right (zeta_tail_rpow_le hN₀ hs) _)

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
