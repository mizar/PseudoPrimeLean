/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalMediumSieve
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ExponentialCommonFactorCountBounds
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogWeightedDifferences

/-! # Chebyshev increments from the interval sieve -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Every prime in the window product lies in the positive interval
through z, so at most z distinct bases can be excluded by the sieve. -/
private theorem window_factor_card (z : ℕ) : (windowPrimorial z).primeFactors.card ≤ z := by
  rw [windowPrimorial, (NumberTheory.PrimeProducts.primeProductLECoprime_data z 1).2]
  have h : NumberTheory.PrimeProducts.primeSetLECoprime z 1 ⊆ Finset.Ioc 0 z := by
    intro p hp
    obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Ioc.mpr ⟨hpr.pos, Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩
  simpa only [Nat.card_Ioc, Nat.sub_zero] using Finset.card_le_card h

/-- The Mangoldt weight of all excluded prime powers through b is
at most z log b. Restricting to a subinterval only removes nonnegative
terms, so no restriction on the ratio of the two endpoints is needed. -/
private theorem window_excluded_le (z : ℕ) (a : ℝ) {b : ℝ} (hb : 1 ≤ b) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with ¬n.Coprime (windowPrimorial z),
        ArithmeticFunction.vonMangoldt n) ≤
      (z : ℝ) * Real.log b := by
  have h :=
    Arithmetic.sum_vonMangoldt_not_coprime_le_card_mul_log (window_primorial_squarefree z).ne_zero
      hb
  apply
    le_trans _
      (h.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (window_factor_card z)) (Real.log_nonneg hb)))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
  · exact fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- Splitting the Chebyshev increment by coprimality leaves a survivor
count times log b and the charge for excluded prime powers. -/
theorem window_psi_sifted {a b : ℝ} (hab : a ≤ b) (hb : 1 ≤ b) (z : ℕ) :
    Chebyshev.psi b - Chebyshev.psi a ≤
      ((∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, if (windowPrimorial z).Coprime n then (1 : ℝ) else 0) + z) *
        Real.log b := by
  rw [Arithmetic.psi_eq_positive_sum, Arithmetic.psi_eq_positive_sum, ←
    Finset.sum_Ioc_consecutive _ (Nat.zero_le ⌊a⌋₊) (Nat.floor_mono hab), add_sub_cancel_left, ←
    Finset.sum_filter_add_sum_filter_not _ (fun n ↦ n.Coprime (windowPrimorial z)), add_mul]
  refine add_le_add ?_ (window_excluded_le z a hb)
  rw [Finset.sum_filter, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hc : n.Coprime (windowPrimorial z)
  · rw [ite_eq_left hc, ite_eq_left hc.symm, one_mul]
    have h := Finset.mem_Ioc.mp hn
    exact
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt h.1))
          ((Nat.le_floor_iff (zero_le_one.trans hb)).mp h.2))
  · rw [ite_eq_right hc, ite_eq_right (mt Nat.Coprime.symm hc), zero_mul]

/-- For log height at least 43 and a positive interval ending at b ≥ 1,
apply the medium sieve to the survivor count and enlarge the excluded
base count to the real cutoff exp(L/4). -/
theorem medium_psi_interval {a b L : ℝ} (hl : 43 ≤ L) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 1 ≤ b) :
    Chebyshev.psi b - Chebyshev.psi a ≤
      ((b - a) / ((1 / 4 + 0.5 / L) * L) + 231.04 * Real.exp (L / 2) / L ^ 2 + Real.exp (L / 4)) *
        Real.log b := by
  apply (window_psi_sifted hab hb ⌊Real.exp (L / 4)⌋₊).trans
  exact
    mul_le_mul_of_nonneg_right
      (add_le_add (medium_sifted_le hl ha hab) (Nat.floor_le (Real.exp_pos _).le))
      (Real.log_nonneg hb)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
