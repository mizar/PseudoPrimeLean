/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalTripleEuler
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Finite prime products and explicit power tails -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The finite tail of a decreasing inverse power is bounded by
the integral from the integer cutoff to infinity. The omitted upper
endpoint contribution is nonpositive. -/
theorem sieve_power_tail {P N : ℕ} {a : ℝ} (hp : 0 < P) (ha : 1 < a) :
    (∑ n ∈ Finset.Ioc P N, (n : ℝ) ^ (-a)) ≤ (P : ℝ) ^ (1 - a) / (a - 1) := by
  have he : 0 < (P : ℝ) := Nat.cast_pos.mpr hp
  have hd := sub_pos.mpr ha
  rcases le_total P N with h | h
  · have hm : AntitoneOn (fun x : ℝ ↦ x ^ (-a)) (Set.Icc (P : ℝ) N) := fun _ hx _ _ hxy ↦
      Real.rpow_le_rpow_of_nonpos (he.trans_le hx.1) hxy (by linarith only [ha])
    have hi := AntitoneOn.sum_le_integral_Ico h hm
    have hn : (0 : ℝ) ∉ Set.uIcc (P : ℝ) N := by
      rw [Set.uIcc_of_le (Nat.cast_le.mpr h)]
      exact fun h₀ ↦ he.not_ge h₀.1
    have ht : Finset.Ioc P N = Finset.Ico (P + 1) (N + 1) := by
      ext n
      rw [Finset.mem_Ioc, Finset.mem_Ico, Nat.succ_le_iff, Nat.lt_succ_iff]
    rw [ht, ← Finset.sum_Ico_add' (fun n : ℕ ↦ (n : ℝ) ^ (-a)) P N 1]
    apply hi.trans
    rw [integral_rpow (Or.inr ⟨by linarith only [ha], hn⟩), show -a + 1 = 1 - a by ring,
      show 1 - a = -(a - 1) by ring, div_neg, ← neg_div, div_le_div_iff_of_pos_right hd]
    linarith only [Real.rpow_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (-(a - 1))]
  · rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty]
    exact div_nonneg (Real.rpow_pos_of_pos he _).le hd.le

/-- A finite upper bound for the zeta series at a>1. The cutoff P
is positive and the power at the initial zero index vanishes. -/
@[expose]
noncomputable def sieveZetaCap (P : ℕ) (a : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 P, (n : ℝ) ^ (-a)) + (P : ℝ) ^ (1 - a) / (a - 1)

/-- The partial Euler product is a sum over integers supported on
the given primes, hence at most the complete positive power series. -/
theorem sieve_prod_le_tsum (s : Finset ℕ) {a : ℝ} (ha : 1 < a) :
    (∏ p ∈ s with p.Prime, (1 - (p : ℝ) ^ (-a))⁻¹) ≤ ∑' n : ℕ, (n : ℝ) ^ (-a) := by
  let f : ℕ →* ℝ :=
    { toFun := fun n ↦ (n : ℝ) ^ (-a)
      map_one' := by rw [Nat.cast_one, Real.one_rpow]
      map_mul' := by
        intro m n
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] }
  have ht {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ) ^ (-a)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hp.one_lt) (by linarith only [ha])
  have he := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric ht s).2
  exact
    he.tsum_eq.ge.trans
      (Summable.tsum_subtype_le (fun n : ℕ ↦ (n : ℝ) ^ (-a)) _
        (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.summable_nat_rpow.mpr (by linarith only [ha])))

/-- Every finite prime product at exponent a>1 is bounded by the
explicit cutoff sum plus the power integral, independently of s. -/
theorem sieve_prod_le_cap (s : Finset ℕ) {a : ℝ} (ha : 1 < a) {P : ℕ} (hp : 0 < P) :
    (∏ p ∈ s with p.Prime, (1 - (p : ℝ) ^ (-a))⁻¹) ≤ sieveZetaCap P a := by
  apply (sieve_prod_le_tsum s ha).trans
  apply (Real.summable_nat_rpow.mpr (by linarith only [ha] : -a < -1)).tsum_le_of_sum_range_le
  intro n
  let f := fun m : ℕ ↦ (m : ℝ) ^ (-a)
  have he : (∑ m ∈ Finset.range (P + 1), f m) = ∑ m ∈ Finset.Icc 1 P, f m := by
    have ht : Finset.Icc 1 P = Finset.Ico 1 (P + 1) := by
      ext m
      rw [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
    rw [ht, Finset.sum_Ico_eq_sub f (Nat.succ_le_succ (Nat.zero_le P)), Finset.sum_range_one,
      show f 0 = 0 by
        unfold f; rw [Nat.cast_zero, Real.zero_rpow (by linarith only [ha])],
      sub_zero]
  have ht : Finset.Ico (P + 1) (P + n + 1) = Finset.Ioc P (P + n) := by
    ext m
    rw [Finset.mem_Ioc, Finset.mem_Ico, Nat.succ_le_iff, Nat.lt_succ_iff]
  apply le_trans (b := ∑ m ∈ Finset.range (P + n + 1), f m)
  · exact
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ((Nat.le_add_left n P).trans (Nat.le_succ _))) fun _ _ _ ↦
        Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← Finset.sum_range_add_sum_Ico f (Nat.succ_le_succ (Nat.le_add_right P n)), he, ht]
  exact add_le_add_right (sieve_power_tail hp ha) _

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
