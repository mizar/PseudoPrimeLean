/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalIntervalSieve

/-! # Euler product for the absolute Selberg weight mass -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Expand a finite Euler product over a squarefree number as the sum
of the corresponding multiplicative weights over all its divisors. -/
theorem squarefree_product_sum {k : ℕ} (hk : Squarefree k) (f : ℕ → ℝ) :
    (∏ p ∈ k.primeFactors, (1 + f p)) = ∑ d ∈ k.divisors, ∏ p ∈ d.primeFactors, f p := by
  classical
  rw [Finset.prod_one_add, ← Nat.divisors_filter_squarefree_of_squarefree hk,
    Nat.sum_divisors_filter_squarefree hk.ne_zero, Nat.factors_eq,
    show (k.primeFactorsList : Multiset ℕ).toFinset = k.primeFactors from Nat.toFinset_factors k]
  apply Finset.sum_congr rfl
  intro s hs
  have he :=
    Nat.primeFactors_prod (s := s)
      (fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp))
  rw [Finset.prod_val]
  change (∏ p ∈ s, f p) = ∏ p ∈ (∏ q ∈ s, q).primeFactors, f p
  rw [he]

/-- For squarefree k the sum of the divisors factors into local
terms 1+p, by expanding the Euler product. -/
private theorem squarefree_sigma {k : ℕ} (hk : Squarefree k) :
    (∑ d ∈ k.divisors, (d : ℝ)) = ∏ p ∈ k.primeFactors, (1 + (p : ℝ)) := by
  rw [squarefree_product_sum hk]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree (hk.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]

/-- The local excess of the divisor ratio over one is 2/(p-1).
Multiplying these excesses over a divisor defines its contribution
after expanding the ratio. -/
@[expose]
noncomputable def windowExcess (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, 2 / ((p : ℝ) - 1)

/-- Every local excess is positive since every prime factor exceeds
one. In particular extending the summation range is safe. -/
theorem window_excess_nonneg (d : ℕ) : 0 ≤ windowExcess d := by
  refine Finset.prod_nonneg fun p hp ↦ div_nonneg zero_le_two (sub_nonneg.mpr ?_)
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le

/-- On squarefree indices the divisor sum divided by the totient is
exactly the sum of local excess products over divisors. -/
theorem window_ratio_eq {k : ℕ} (hk : Squarefree k) :
    (∑ d ∈ k.divisors, (d : ℝ)) / k.totient = ∑ d ∈ k.divisors, windowExcess d := by
  rw [squarefree_sigma hk, Nat.totient_eq_div_primeFactors_mul,
    Nat.prod_primeFactors_of_squarefree hk, Nat.div_self (Nat.pos_of_ne_zero hk.ne_zero), one_mul,
    Nat.cast_prod, ← Finset.prod_div_distrib]
  unfold windowExcess
  rw [← squarefree_product_sum hk]
  apply Finset.prod_congr rfl
  intro p hp
  have h := (Nat.prime_of_mem_primeFactors hp).one_lt
  have ht : (1 : ℝ) < p := by exact_mod_cast h
  rw [Nat.cast_sub h.le, Nat.cast_one, div_eq_iff (sub_pos.mpr ht).ne', add_mul,
    div_mul_cancel₀ _ (sub_pos.mpr ht).ne']
  ring

/-- A second Euler product sums the excess divided by the divisor.
The reciprocal divisor accounts for the density of its multiples. -/
theorem window_excess_product {P : ℕ} (hp : Squarefree P) :
    (∑ d ∈ P.divisors, windowExcess d / d) =
      ∏ p ∈ P.primeFactors, (1 + 2 / ((p : ℝ) * (p - 1))) := by
  rw [squarefree_product_sum hp]
  apply Finset.sum_congr rfl
  intro d hd
  have he : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (hp.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]
  rw [windowExcess, he, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [← div_mul_eq_div_div, mul_comm]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
