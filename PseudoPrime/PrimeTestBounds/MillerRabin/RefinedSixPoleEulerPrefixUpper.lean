/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerPrefix1000
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerBuckets
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerPrefix1000
import Mathlib.Tactic.Ring

/-! Certified upper bound for the refined Euler prefix through 1000. -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Bound a prime-power Euler term using certified upper endpoints for its logarithm
and negative power. -/
theorem refined_euler_primePower_upper {p k n : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hn : n = p ^ k)
    {hi v : ℝ} (hl : Real.log p ≤ hi) (hv : (n : ℝ) ^ (-79 / 50 : ℝ) ≤ v) :
    ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n ≤
      hi * v * (3 + (81 / 25 : ℝ) * (k : ℝ) * hi + (729 / 625 : ℝ) * ((k : ℝ) * hi) ^ 2) / 8 := by
  have hΛ : ArithmeticFunction.vonMangoldt n = Real.log p := by
    rw [hn, ArithmeticFunction.vonMangoldt_apply_pow hk,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hlog : Real.log n = (k : ℝ) * Real.log p := by rw [hn, Nat.cast_pow, Real.log_pow]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hi0 : 0 ≤ hi := hp0.trans hl
  have hkl : Real.log n ≤ (k : ℝ) * hi := by
    rw [hlog]
    exact mul_le_mul_of_nonneg_left hl hk0
  have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hsq := pow_le_pow_left₀ hlog0 hkl 2
  have hpoly :
    3 + (81 / 25 : ℝ) * Real.log n + (729 / 625 : ℝ) * (Real.log n) ^ 2 ≤
      3 + (81 / 25 : ℝ) * ((k : ℝ) * hi) + (729 / 625 : ℝ) * ((k : ℝ) * hi) ^ 2 := by
    linarith only [hkl, hsq]
  have hpoly0 : 0 ≤ 3 + (81 / 25 : ℝ) * Real.log n + (729 / 625 : ℝ) * (Real.log n) ^ 2 := by
    nlinarith only [hlog0, sq_nonneg (Real.log n)]
  have hpow0 : 0 ≤ (n : ℝ) ^ (-79 / 50 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hv0 : 0 ≤ v := hpow0.trans hv
  have h1 := mul_le_mul hl hv hpow0 hi0
  have h2 := mul_le_mul h1 hpoly hpoly0 (mul_nonneg hi0 hv0)
  rw [hΛ]
  unfold refinedSixEulerWeight
  rw [neg_div, Real.rpow_neg (Nat.cast_nonneg n)] at h2
  simp only [div_eq_mul_inv, mul_inv_rev] at h2 ⊢
  nlinarith only [h2]

/-- Evaluate the upper contribution on a certified prime-power atom. -/
def refinedEulerUpperContribution (r : RefinedEulerAtom) : ℚ :=
  r.hi * (r.v + 1 / 1000000000000) *
      (3 + (81 / 25 : ℚ) * r.k * r.hi + (729 / 625 : ℚ) * ((r.k : ℚ) * r.hi) ^ 2) /
    8

/-- The rational upper contribution of a prime-power row with a one-trillionth power allowance. -/
def refinedEulerAtomUpper (n : ℕ) (r : RefinedEulerAtom) : ℚ :=
  if IsPrimePow n then refinedEulerUpperContribution r else 0

/-- Check the negative-power upper endpoint used by the Euler row. -/
def refinedEulerUpperCheck (n : ℕ) (r : RefinedEulerAtom) : Bool :=
  AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck n 0 (r.v + 1 / 1000000000000) 79 50

/-- A checked prime-power row bounds its refined Euler contribution above. -/
theorem refined_euler_upper_atom_sound {n : ℕ} {r : RefinedEulerAtom}
    (hc : IsPrimePow n → refinedEulerAtomCheck 24 n r = true)
    (hu : IsPrimePow n → refinedEulerUpperCheck n r = true) :
    ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n ≤
      (refinedEulerAtomUpper n r : ℝ) := by
  by_cases hn : IsPrimePow n
  · have h := hc hn
    simp only [refinedEulerAtomCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    have hl := Analysis.rationalLogIntervalCheck_sound h.2.1
    have hv := AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (hu hn)
    simp only [Rat.cast_natCast] at hl hv
    norm_num only at hv
    have he :=
      refined_euler_primePower_upper h.1.1 h.1.2.1 h.1.2.2.1.symm hl.2
        (by
          simpa only [neg_div, refinedEulerUpperCheck, Rat.cast_add, Rat.cast_div, Rat.cast_one,
            Rat.cast_ofNat] using hv.2)
    simpa only [refinedEulerAtomUpper, ite_eq_left hn, refinedEulerUpperContribution, Rat.cast_mul,
      Rat.cast_add, Rat.cast_natCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_pow] using he
  · have hz := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn
    simp only [refinedEulerAtomUpper, ite_eq_right hn, Rat.cast_zero, hz, zero_mul, le_refl]

/-- Verify the extra upper power enclosure on the raw rows of each bucket. -/
private theorem refined_euler_upper_buckets (i : Fin 16) :
    refinedEulerBucketCheck refinedEulerUpperCheck i = true := by fin_cases i <;> decide +kernel

/-- The 193 stored rows pass their upper negative-power checks. -/
theorem refined_euler_upper_check :
    ∀ n ∈ refinedEulerPrefixSet,
      IsPrimePow n → refinedEulerUpperCheck n (refinedEulerData n) = true := by
  intro n hn _
  exact refined_euler_check_of_buckets refined_euler_upper_buckets hn

/-- All prime powers at most 1000 occur in the stored prefix. -/
theorem refined_euler_prefix_support :
    ∀ n ∈ Finset.Ioc 0 1000, IsPrimePow n → n ∈ refinedEulerPrefixSet := by
  exact refined_euler_checked_support

/-- Exact rational refinedupper totals for the sixteen certified buckets. -/
private def refinedUpperTotals : Fin 16 → ℚ
  | 0 => 9107094518201077137194058048730333370428887 / 5000000000000000000000000000000000000000000
  | 1 => 1329263141975066727019134446814519471130107 / 5000000000000000000000000000000000000000000
  | 2 => 82937195209731217248863119018895646840219 / 625000000000000000000000000000000000000000
  | 3 => 50898869211467206169794904635113487129113 / 625000000000000000000000000000000000000000
  | 4 => 43149730530729319909479116943147930234261 / 625000000000000000000000000000000000000000
  | 5 => 230029604750704812259202025800106104357763 / 5000000000000000000000000000000000000000000
  | 6 => 22179402524383831916573614221532967230431 / 625000000000000000000000000000000000000000
  | 7 => 167040972917611567820181788003273107438923 / 5000000000000000000000000000000000000000000
  | 8 => 111848441756003010656299645348285692551511 / 5000000000000000000000000000000000000000000
  | 9 => 59201152977589644490298562794884823979363 / 2500000000000000000000000000000000000000000
  | 10 => 113476632357708400489051983478989773209863 / 5000000000000000000000000000000000000000000
  | 11 => 41931959075612158915737531756269723821767 / 2500000000000000000000000000000000000000000
  | 12 => 16510761752851885748631168378210861021387 / 1000000000000000000000000000000000000000000
  | 13 => 17978822812674505880628058944206924032113 / 1250000000000000000000000000000000000000000
  | 14 => 55530386962900595780298285800220759301857 / 5000000000000000000000000000000000000000000
  | _ => 21215127717380683658505422133271108648329 / 2500000000000000000000000000000000000000000

/-- At the upper endpoint add one trillionth to the power before forming
the common numerator. The grid identities keep the contribution exact. -/
private theorem euler_num_upper (r : RefinedEulerAtom) (h : prefixScaleOk r) :
    refinedEulerUpperContribution r * (5000 * 10 ^ 39) =
      (eulerNumerator r.k (prefixTicks (10 ^ 9) r.hi) (prefixTicks (10 ^ 12) r.v + 1) : ℚ) := by
  simp only [eulerNumerator, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat,
    Int.cast_natCast, Int.cast_one, prefix_ticks_eq h.2.1, prefix_ticks_eq h.2.2, Nat.cast_pow,
    Nat.cast_ofNat, refinedEulerUpperContribution]
  ring

/-- Verify each stored total by computing its direct row sum. -/
private theorem refinedUpper_total_eq (i : Fin 16) :
    refinedEulerBucketSum refinedEulerUpperContribution i = refinedUpperTotals i := by
  refine
    prefix_total i refinedEulerUpperContribution
      (fun r ↦ eulerNumerator r.k (prefixTicks (10 ^ 9) r.hi) (prefixTicks (10 ^ 12) r.v + 1))
      (5000 * 10 ^ 39) (by decide +kernel) euler_num_upper ?_
  fin_cases i <;> decide +kernel

/-- The rational upper row sum is strictly below 13107/5000. -/
theorem refined_euler_prefix_rational_upper :
    ∑ n ∈ refinedEulerPrefixSet, refinedEulerAtomUpper n (refinedEulerData n) <
      (13107 / 5000 : ℚ) := by
  rw [refined_euler_sum_eq_totals refinedEulerAtomUpper refinedEulerUpperContribution
      (fun _ _ hp ↦ ite_eq_left hp) refinedUpperTotals refinedUpper_total_eq]
  decide +kernel

/-- All stored prefix indices lie in the interval from one to 1000. -/
theorem refined_euler_prefix_subset : refinedEulerPrefixSet ⊆ Finset.Ioc 0 1000 := by
  exact refined_euler_checked_subset

/-- The refined Euler prefix through 1000 is below 13107/5000. -/
theorem refined_euler_prefix_1000_upper :
    (∑ n ∈ Finset.Ioc 0 1000, ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n) <
      (13107 / 5000 : ℝ) := by
  have he :
    (∑ n ∈ Finset.Ioc 0 1000, ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n) =
      ∑ n ∈ refinedEulerPrefixSet, ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n := by
    symm
    apply Finset.sum_subset refined_euler_prefix_subset
    intro n hn hn'
    have hnp : ¬IsPrimePow n := fun hp ↦ hn' (refined_euler_prefix_support n hn hp)
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp, zero_mul]
  have hu :
    (∑ n ∈ refinedEulerPrefixSet, ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n) ≤
      ((∑ n ∈ refinedEulerPrefixSet, refinedEulerAtomUpper n (refinedEulerData n) : ℚ) : ℝ) := by
    rw [Rat.cast_sum]
    apply Finset.sum_le_sum
    intro n hn
    exact
      refined_euler_upper_atom_sound (refined_euler_prefix_check n hn)
        (refined_euler_upper_check n hn)
  have hr :
    ((∑ n ∈ refinedEulerPrefixSet, refinedEulerAtomUpper n (refinedEulerData n) : ℚ) : ℝ) <
      (((13107 / 5000 : ℚ) : ℝ)) :=
    Rat.cast_lt.mpr refined_euler_prefix_rational_upper
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr
  rw [he]
  exact hu.trans_lt hr

end PseudoPrime.PrimeTestBounds.MillerRabin
