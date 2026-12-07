/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevIntervalPrefix
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial

/-! # Lower Chebyshev increments from batch primality checks -/

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- Multiply the integers in the consecutive range of length `2 ^ d`
starting at `first` that do not exceed `bound`. Halving the range
at each step avoids a linear factorial recursion in the batch check. -/
@[expose]
public def batchRangeProduct (bound : ℕ) : (d first : ℕ) → ℕ
  | 0, first => if first ≤ bound then first else 1
  | d + 1, first =>
    if bound < first then 1
    else batchRangeProduct bound d first * batchRangeProduct bound d (first + 2 ^ d)

private theorem bounded_range_product_eq (bound d first : ℕ) :
    batchRangeProduct bound d first =
      ∏ i ∈ Finset.range (2 ^ d), if first + i ≤ bound then first + i else 1 := by
  induction d generalizing first with
  | zero => simp only [batchRangeProduct, pow_zero, Finset.prod_range_one, Nat.add_zero]
  | succ d ih =>
    by_cases h : bound < first
    · rw [batchRangeProduct, ite_eq_left h, Finset.prod_eq_one]
      intro i _
      exact ite_eq_right ((h.trans_le (Nat.le_add_right first i)).not_ge)
    · rw [batchRangeProduct, ite_eq_right h, pow_succ, Nat.mul_two, Finset.prod_range_add, ih, ih]
      simp only [Nat.add_assoc]

/-- Whenever the range covers `bound`, the batch modulus is precisely its factorial. -/
public theorem batch_factorial_eq {bound depth : ℕ} (h : bound ≤ 2 ^ depth) :
    batchRangeProduct bound depth 1 = bound.factorial := by
  rw [bounded_range_product_eq, Nat.factorial_eq_prod_range_add_one]
  simp only [Nat.add_comm 1]
  calc
    _ = ∏ i ∈ Finset.range bound, if i + 1 ≤ bound then i + 1 else 1 := by
      symm
      exact
        Finset.prod_subset (Finset.range_mono h) fun i _ hi ↦
          ite_eq_right (fun hi' ↦ hi (Finset.mem_range.mpr (Nat.succ_le_iff.mp hi')))
    _ = _ :=
      Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Nat.succ_le_of_lt (Finset.mem_range.mp hi))

/-- An integer greater than one below `(bound + 1)^2` is prime if it divides
a product certified coprime to `bound!`. Every composite has a prime
divisor at most `bound`, which would divide both products. -/
public theorem prime_of_batch_coprime {n product bound : ℕ} (hn : 2 ≤ n)
    (hbound : n < (bound + 1) ^ 2) (hdiv : n ∣ product) (hc : product.Coprime bound.factorial) :
    n.Prime := by
  by_contra hnp
  have hcop := hc.of_dvd_left hdiv
  have hlo := (Nat.coprime_factorial_iff (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hn))).mp hcop
  have hsq := Nat.pow_le_pow_left (Nat.succ_le_of_lt hlo) 2
  exact hbound.not_ge (hsq.trans (Nat.minFac_sq_le_self (Nat.zero_lt_two.trans_le hn) hnp))

/-- The logarithm of a product of distinct candidates in `(a,b]` bounds
the Mangoldt increment below once batch coprimality certifies their primality.
The product may divide a larger product shared by several intervals. -/
public theorem psi_prefix_of_prime_batch {a b bound depth product : ℕ} {s : Finset ℕ} (hab : a ≤ b)
    (ha : 1 ≤ a) (hb : b < (bound + 1) ^ 2) (hs : s ⊆ Finset.Ioc a b) (hdepth : bound ≤ 2 ^ depth)
    (hdiv : (∏ n ∈ s, n) ∣ product)
    (hcheck : Nat.gcd product (batchRangeProduct bound depth 1) = 1) :
    Chebyshev.psi a + Real.log ((∏ n ∈ s, n : ℕ) : ℝ) ≤ Chebyshev.psi b := by
  have hc : product.Coprime bound.factorial := (batch_factorial_eq hdepth) ▸ hcheck
  have hprime (n : ℕ) (hns : n ∈ s) : n.Prime :=
    prime_of_batch_coprime (Nat.succ_le_of_lt (ha.trans_lt (Finset.mem_Ioc.mp (hs hns)).1))
      ((Finset.mem_Ioc.mp (hs hns)).2.trans_lt hb) ((Finset.dvd_prod_of_mem id hns).trans hdiv) hc
  rw [← psi_prefix_add_interval hab, Nat.cast_prod,
    Real.log_prod (fun n hns ↦ Nat.cast_ne_zero.mpr (hprime n hns).ne_zero)]
  apply add_le_add_right
  calc
    _ = ∑ n ∈ s, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_congr rfl fun n hns ↦
        (ArithmeticFunction.vonMangoldt_apply_prime (hprime n hns)).symm
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)

/-- A lower logarithm bound for the positive leading bits of a batch
product gives a lower bound for the complete product. The discarded
bits are rounded down before the logarithm, and each shifted bit adds
at least the chosen lower bound for log two. -/
public theorem batch_log_lower {product shift : ℕ} {lo lo₂ : ℝ} (hpos : 0 < product >>> shift)
    (hlo : lo ≤ Real.log ((product >>> shift : ℕ) : ℝ)) (hlo₂ : lo₂ ≤ Real.log 2) :
    lo + (shift : ℝ) * lo₂ ≤ Real.log (product : ℝ) := by
  have hTop := Nat.div_mul_le_self product (2 ^ shift)
  rw [← Nat.shiftRight_eq_div_pow] at hTop
  have hcast := (Nat.cast_le (α := ℝ)).mpr hTop
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
  have hp : 0 < ((product >>> shift : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
  have hpow : (0 : ℝ) < 2 ^ shift := pow_pos (by norm_num only) _
  have hlog := Real.log_le_log (mul_pos hp hpow) hcast
  rw [Real.log_mul hp.ne' hpow.ne', Real.log_pow] at hlog
  exact (add_le_add hlo (mul_le_mul_of_nonneg_left hlo₂ (Nat.cast_nonneg shift))).trans hlog

end PseudoPrime.AnalyticNumberTheory.Arithmetic
