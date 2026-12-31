/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerPrefixUpper
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerBuckets
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerPrefix1000

/-! Certified lower bound for Chebyshev psi at 1000. -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The rational lower contribution to Chebyshev psi for a certified prime-power row. -/
def refinedPsiLower (n : ℕ) (r : RefinedEulerAtom) : ℚ :=
  if IsPrimePow n then r.lo else 0

/-- Each checked prime-power row gives a lower bound for its von Mangoldt value. -/
theorem refined_psi_row_lower {n : ℕ} {r : RefinedEulerAtom}
    (hc : IsPrimePow n → refinedEulerAtomCheck 24 n r = true) :
    (refinedPsiLower n r : ℝ) ≤ ArithmeticFunction.vonMangoldt n := by
  by_cases hn : IsPrimePow n
  · have h := hc hn
    simp only [refinedEulerAtomCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    have hl := Analysis.rationalLogIntervalCheck_sound h.2.1
    simp only [Rat.cast_natCast] at hl
    have hΛ : ArithmeticFunction.vonMangoldt n = Real.log r.p := by
      rw [← h.1.2.2.1, ArithmeticFunction.vonMangoldt_apply_pow h.1.2.1,
        ArithmeticFunction.vonMangoldt_apply_prime h.1.1]
    simpa only [refinedPsiLower, ite_eq_left hn, hΛ] using hl.1
  · have hz := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn
    simp only [refinedPsiLower, ite_eq_right hn, Rat.cast_zero, hz, le_refl]

/-- Exact rational refinedpsi totals for the sixteen certified buckets. -/
private def refinedPsiTotals : Fin 16 → ℚ
  | 0 => 61644083677 / 1000000000
  | 1 => 32297080707 / 500000000
  | 2 => 12813682481 / 200000000
  | 3 => 30246632403 / 500000000
  | 4 => 35702078961 / 500000000
  | 5 => 15919812253 / 250000000
  | 6 => 60350610933 / 1000000000
  | 7 => 67871213733 / 1000000000
  | 8 => 10857791061 / 200000000
  | 9 => 3282426489 / 50000000
  | 10 => 35757067059 / 500000000
  | 11 => 60527797553 / 1000000000
  | 12 => 13380004809 / 200000000
  | 13 => 32123311193 / 500000000
  | 14 => 27342310301 / 500000000
  | _ => 5595634153 / 125000000

/-- Verify each stored total by computing its direct row sum. -/
private theorem refinedPsi_total_eq (i : Fin 16) :
    refinedEulerBucketSum RefinedEulerAtom.lo i = refinedPsiTotals i := by
  refine
    prefix_total i RefinedEulerAtom.lo (fun r ↦ prefixTicks (10 ^ 9) r.lo) (10 ^ 9)
      (by decide +kernel) ?_ ?_
  · intro r hr
    rw [prefix_ticks_eq hr.1, Nat.cast_pow, Nat.cast_ofNat]
  · fin_cases i <;> decide +kernel

/-- The rational lower row sum is greater than 24917/25. -/
theorem refined_psi_rational_lower :
    (24917 / 25 : ℚ) < ∑ n ∈ refinedEulerPrefixSet, refinedPsiLower n (refinedEulerData n) := by
  rw [refined_euler_sum_eq_totals refinedPsiLower RefinedEulerAtom.lo (fun _ _ hp ↦ ite_eq_left hp)
      refinedPsiTotals refinedPsi_total_eq]
  decide +kernel

/-- The Chebyshev psi value at 1000 exceeds 24917/25. -/
theorem refined_psi_1000_lower : (24917 / 25 : ℝ) < Chebyshev.psi 1000 := by
  have he : Chebyshev.psi 1000 = ∑ n ∈ refinedEulerPrefixSet, ArithmeticFunction.vonMangoldt n := by
    simp only [Chebyshev.psi, Nat.floor_ofNat]
    symm
    apply Finset.sum_subset refined_euler_prefix_subset
    intro n hn hn'
    have hnp : ¬IsPrimePow n := fun hp ↦ hn' (refined_euler_prefix_support n hn hp)
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
  have hu :
    ((∑ n ∈ refinedEulerPrefixSet, refinedPsiLower n (refinedEulerData n) : ℚ) : ℝ) ≤
      ∑ n ∈ refinedEulerPrefixSet, ArithmeticFunction.vonMangoldt n := by
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum (fun n hn ↦ refined_psi_row_lower (refined_euler_prefix_check n hn))
  have hr :
    (((24917 / 25 : ℚ) : ℝ)) <
      ((∑ n ∈ refinedEulerPrefixSet, refinedPsiLower n (refinedEulerData n) : ℚ) : ℝ) :=
    Rat.cast_lt.mpr refined_psi_rational_lower
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr
  rw [he]
  exact hr.trans_le hu

end PseudoPrime.PrimeTestBounds.MillerRabin
