/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSixthHead

/-! # Explicit bounds for the two arithmetic sums -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The upper endpoints through 64 and the integral tail give
a zeta cap of 3.60290 at exponent 8/6. -/
private theorem sixth_zeta_8 : sieveZetaCap 64 (8 / 6) ≤ 3.60290 := by
  have h := sixth_zeta_bound sixth_check_8
  rw [show sixthSum 8 = 285289392 by decide +kernel] at h
  norm_num only [Nat.cast_ofNat] at h ⊢
  exact h.trans (by norm_num only)

/-- The upper endpoints through 64 and the integral tail give
a zeta cap of 2.61336 at exponent 9/6. -/
private theorem sixth_zeta_9 : sieveZetaCap 64 (9 / 6) ≤ 2.61336 := by
  have h := sixth_zeta_bound sixth_check_9
  rw [show sixthSum 9 = 236335790 by decide +kernel] at h
  norm_num only [Nat.cast_ofNat] at h ⊢
  exact h.trans (by norm_num only)

/-- The upper endpoints through 64 and the integral tail give
a zeta cap of 2.12402 at exponent 10/6. -/
private theorem sixth_zeta_10 : sieveZetaCap 64 (10 / 6) ≤ 2.12402 := by
  have h := sixth_zeta_bound sixth_check_10
  rw [show sixthSum 10 = 203026897 by decide +kernel] at h
  norm_num only [Nat.cast_ofNat] at h ⊢
  exact h.trans (by norm_num only)

/-- The upper endpoints through 64 and the integral tail give
a zeta cap of 1.51241 at exponent 13/6. -/
private theorem sixth_zeta_13 : sieveZetaCap 64 (13 / 6) ≤ 1.51241 := by
  have h := sixth_zeta_bound sixth_check_13
  rw [show sixthSum 13 = 150571074 by decide +kernel] at h
  norm_num only [Nat.cast_ofNat] at h ⊢
  exact h.trans (by norm_num only)

/-- The upper endpoints through 64 and the integral tail give
a zeta cap of 1.64507 at exponent 12/6. -/
private theorem sixth_zeta_12 : sieveZetaCap 64 (12 / 6) ≤ 1.64507 := by
  have h := sixth_zeta_bound sixth_check_12
  rw [show sixthSum 12 = 162944035 by decide +kernel] at h
  norm_num only [Nat.cast_ofNat] at h ⊢
  exact h.trans (by norm_num only)

/-- The upper endpoints through 64 and the integral tail give
a zeta cap of 1.41520 at exponent 14/6. -/
private theorem sixth_zeta_14 : sieveZetaCap 64 (14 / 6) ≤ 1.41520 := by
  have h := sixth_zeta_bound sixth_check_14
  rw [show sixthSum 14 = 141226611 by decide +kernel] at h
  norm_num only [Nat.cast_ofNat] at h ⊢
  exact h.trans (by norm_num only)

/-- For s below one, the tangent line at zero bounds exp(-s)
from below and hence bounds exp(s) from above. -/
private theorem sixth_tail_exp {s : ℝ} (h : s < 1) : Real.exp s ≤ 1 / (1 - s) := by
  have ht := Real.add_one_le_exp (-s)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at ht
  rw [le_div_iff₀ (sub_pos.mpr h), mul_comm, sub_eq_neg_add]
  exact ht

/-- The correction beyond 64 costs at most a factor of 1.0101
for the first triple, by the exact powers of 64. -/
private theorem sixth_tail_1 : correctionTail (8 / 6) (9 / 6) (10 / 6) ≤ 1.0101 := by
  have he (k : ℕ) := sixth_at_cutoff k
  have ha := he 8
  have hb := he 9
  have hc := he 10
  simp only [Nat.cast_ofNat] at ha hb hc
  rw [correctionTail, ha, hb, hc]
  exact (sixth_tail_exp (by norm_num only)).trans (by norm_num only)

/-- The correction beyond 64 costs at most a factor of 1.00043
for the second triple, by the exact powers of 64. -/
private theorem sixth_tail_2 : correctionTail (13 / 6) (12 / 6) (14 / 6) ≤ 1.00043 := by
  have he (k : ℕ) := sixth_at_cutoff k
  have ha := he 13
  have hb := he 12
  have hc := he 14
  simp only [Nat.cast_ofNat] at ha hb hc
  rw [correctionTail, ha, hb, hc]
  exact (sixth_tail_exp (by norm_num only)).trans (by norm_num only)

/-- The empty Euler product gives a positive lower bound on the
cap, as needed when multiplying the three upper estimates. -/
private theorem sixth_cap_nonneg {u : ℝ} (hu : 1 < u) : 0 ≤ sieveZetaCap 64 u := by
  have h := sieve_prod_le_cap ∅ hu (by decide : 0 < 64)
  rw [Finset.filter_empty, Finset.prod_empty] at h
  exact zero_le_one.trans h

/-- Product of the five outward bounds for the first triple. -/
theorem sixth_cap_1 : tripleCap (8 / 6) (9 / 6) (10 / 6) ≤ 31.87406 := by
  have h := mul_le_mul sixth_head_1 sixth_tail_1 (Real.exp_pos _).le (by norm_num only)
  have h₁ := mul_le_mul h sixth_zeta_8 (sixth_cap_nonneg (by norm_num only)) (by norm_num only)
  have h₂ := mul_le_mul h₁ sixth_zeta_9 (sixth_cap_nonneg (by norm_num only)) (by norm_num only)
  exact
    (mul_le_mul h₂ sixth_zeta_10 (sixth_cap_nonneg (by norm_num only)) (by norm_num only)).trans
      (by norm_num only)

/-- Product of the five outward bounds for the second triple. -/
theorem sixth_cap_2 : tripleCap (13 / 6) (12 / 6) (14 / 6) ≤ 6.69467 := by
  have h := mul_le_mul sixth_head_2 sixth_tail_2 (Real.exp_pos _).le (by norm_num only)
  have h₁ := mul_le_mul h sixth_zeta_13 (sixth_cap_nonneg (by norm_num only)) (by norm_num only)
  have h₂ := mul_le_mul h₁ sixth_zeta_12 (sixth_cap_nonneg (by norm_num only)) (by norm_num only)
  exact
    (mul_le_mul h₂ sixth_zeta_14 (sixth_cap_nonneg (by norm_num only)) (by norm_num only)).trans
      (by norm_num only)

/-- The two triple sums in (E8) are at most 32 and 7 for every
cutoff. The finite Euler product estimate is uniform in z. -/
theorem sieve_triple_bounds (z : ℕ) : SieveTripleBounds z := by
  have h₁ := sixth_cap_1
  have h₂ := sixth_cap_2
  norm_num only at h₁ h₂
  constructor
  · exact
      (sieve_triple_cap z (by norm_num only) (by norm_num only) (by norm_num only)).trans
        (h₁.trans (by norm_num only))
  · exact
      (sieve_triple_cap z (by norm_num only) (by norm_num only) (by norm_num only)).trans
        (h₂.trans (by norm_num only))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
