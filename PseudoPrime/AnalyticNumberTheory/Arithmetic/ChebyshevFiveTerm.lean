/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Elementary five-term Chebyshev estimates

The weight at `1, 2, 3, 5, 30` gives a lower bound for `psi` and an upper bound for
`psi x - psi (x / 6)`. The proof only uses logarithmic sum bounds and a periodic floor mask.
No prime enumeration, analytic hypothesis, or additional axiom is used.

Adapted from the work of PrimeNumberTheoremAnd contributors in
`PrimeNumberTheoremAnd/IEANTN/Chebyshev.lean` at commit
`a5154676af9aa3095150ee410cdda80555aa0642` of
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.
The logarithmic sum estimates are reused from mathlib. Keeping the constant term `-1`
in the five-term sum sharpens the difference upper bound from `-5` to `-7`.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- The classical Chebyshev slope from the weights at `1, 2, 3, 5, 30`.
It is approximately `0.921292`; the logarithms remain exact in all bounds. -/
noncomputable def chebyshevSlope : ℝ :=
  (7 / 15) * Real.log 2 + (3 / 10) * Real.log 3 + (1 / 6) * Real.log 5

/-- A rational enclosure of the classical Chebyshev slope, using mathlib log bounds. -/
theorem chebyshevSlope_bounds :
    92129 / 100000 ≤ chebyshevSlope ∧ chebyshevSlope ≤ 92130 / 100000 := by
  unfold chebyshevSlope
  constructor <;>
    linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9,
      Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

/-- The logarithmic sum over positive integers at most `x`, using the same index
set as Chebyshev's function. -/
private noncomputable def T (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log n

/-- Mathlib's two logarithmic sum bounds for the five scaled arguments. -/
private theorem T_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x + 1 ≤ T x ∧ T x ≤ x * Real.log x - x + Real.log x + 1 :=
  ⟨Real.le_sum_log hx, Real.sum_log_le hx⟩

/-- The convolution of the von Mangoldt function with zeta gives the logarithm.
Summing it counts the multiples of each positive integer by a natural quotient. -/
private theorem T_eq_sum (x : ℝ) :
    T x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * ↑(⌊x⌋₊ / n) := by
  unfold T
  simp only [← ArithmeticFunction.log_apply, ← ArithmeticFunction.vonMangoldt_mul_zeta]
  exact ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum _ _

/-- Expand the sum for a scaled endpoint to the common interval. The extra terms
vanish since the quotient is zero beyond `N / k`. -/
private theorem extend_quotient_sum (N k : ℕ) :
    (∑ n ∈ Finset.Ioc 0 (N / k), ArithmeticFunction.vonMangoldt n * ↑(N / k / n)) =
      ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n * ↑(N / n / k) := by
  simp_rw [Nat.div_right_comm N k]
  refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right (Nat.div_le_self N k)) ?_
  intro n hn hnot
  have hlt : N / k < n :=
    lt_of_not_ge fun h ↦ hnot (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1, h⟩)
  rw [Nat.div_right_comm N n, Nat.div_eq_of_lt hlt, Nat.cast_zero, mul_zero]

/-- The five-term floor weight evaluated at a natural quotient. All divisions take
place in the naturals before the signed combination is formed in the integers. -/
private def E (n : ℕ) : ℤ :=
  (n : ℤ) - ↑(n / 2) - ↑(n / 3) - ↑(n / 5) + ↑(n / 30)

/-- Each divisor of 30 contributes its exact increment over any number of periods. -/
private theorem quotient_add_periods (r q k c : ℕ) (hk : 0 < k) (h : 30 = k * c) :
    (r + 30 * q) / k = r / k + c * q := by rw [h, Nat.mul_assoc, Nat.add_mul_div_left _ _ hk]

/-- The increments cancel because 30 − 15 − 10 − 6 + 1 = 0. -/
private theorem E_add_periods (r q : ℕ) : E (r + 30 * q) = E r := by
  unfold E
  rw [quotient_add_periods r q 2 15 (by decide) rfl, quotient_add_periods r q 3 10 (by decide) rfl,
    quotient_add_periods r q 5 6 (by decide) rfl, Nat.add_mul_div_left _ _ (by decide : 0 < 30)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- A quotient between one and five contributes its full Mangoldt weight. -/
private theorem E_eq_one {n : ℕ} (h1 : 0 < n) (h6 : n < 6) : E n = 1 := by
  have h : ∀ i : Fin 6, 0 < i.val → E i.val = 1 := by decide +kernel
  exact h ⟨n, h6⟩ h1

/-- The kernel checks every residue class. Periodicity then gives a binary weight
for every natural quotient, including zero. -/
private theorem E_binary (n : ℕ) : E n = 0 ∨ E n = 1 := by
  have h : ∀ i : Fin 30, E i.val = 0 ∨ E i.val = 1 := by decide +kernel
  have he := E_add_periods (n % 30) (n / 30)
  rw [Nat.mod_add_div] at he
  rw [he]
  exact h ⟨n % 30, Nat.mod_lt n (by decide)⟩

/-- The real weights used in the two Mangoldt sums lie between zero and one. -/
private theorem E_bound (n : ℕ) : 0 ≤ (E n : ℝ) ∧ (E n : ℝ) ≤ 1 := by
  rcases E_binary n with h | h
  · rw [h, Int.cast_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [h, Int.cast_one]
    exact ⟨zero_le_one, le_rfl⟩

/-- Combine the five logarithmic sums with coefficients `1, -1, -1, -1, 1`.
This is the quantity estimated both by the floor weights and by log integrals. -/
private noncomputable def U (x : ℝ) : ℝ :=
  T x - T (x / 2) - T (x / 3) - T (x / 5) + T (x / 30)

/-- All five sums have a common upper index after inserting their vanishing tails.
Combining coefficients gives the integer weight at the quotient `⌊x⌋₊ / n`. -/
private theorem weighted_eq_sum (x : ℝ) :
    U x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (E (⌊x⌋₊ / n) : ℝ) := by
  simp only [U, T_eq_sum, Nat.floor_div_ofNat]
  rw [extend_quotient_sum _ 2, extend_quotient_sum _ 3, extend_quotient_sum _ 5,
    extend_quotient_sum _ 30]
  simp only [E, Int.cast_add, Int.cast_sub, Int.cast_natCast, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The weighted sum is at most `ψ x` since every weight is at most one and
the von Mangoldt function is nonnegative. -/
private theorem psi_ge_weighted (x : ℝ) : U x ≤ Chebyshev.psi x := by
  rw [weighted_eq_sum, Chebyshev.psi]
  exact
    Finset.sum_le_sum fun _ _ ↦
      mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (E_bound _).2

/-- In the interval remaining after subtracting the first sixth, the quotient is
positive and strictly less than six, so the corresponding weight is one. -/
private theorem E_eq_one_of_mem_sdiff {N n : ℕ} (hn : n ∈ Finset.Ioc 0 N \ Finset.Ioc 0 (N / 6)) :
    E (N / n) = 1 := by
  obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨hpos, hle⟩ := Finset.mem_Ioc.mp hmem
  have hlt : N / 6 < n := lt_of_not_ge fun h ↦ hnot (Finset.mem_Ioc.mpr ⟨hpos, h⟩)
  have hmul := (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mp hlt
  exact E_eq_one (Nat.div_pos hle hpos) (Nat.div_lt_of_lt_mul hmul)

/-- The weight is one on the difference interval and nonnegative elsewhere.
This proves the scale-six comparison without a positivity assumption on `x`. -/
private theorem psi_diff_le_weighted (x : ℝ) : Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ U x := by
  rw [weighted_eq_sum, Chebyshev.psi, Chebyshev.psi, Nat.floor_div_ofNat]
  have hs := Finset.Ioc_subset_Ioc_right (a := 0) (Nat.div_le_self ⌊x⌋₊ 6)
  rw [← Finset.sum_sdiff_eq_sub hs, ← Finset.sum_sdiff hs]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun n hn ↦ ?_) (Finset.sum_nonneg fun _ _ ↦ ?_)
  · rw [E_eq_one_of_mem_sdiff hn, Int.cast_one, mul_one]
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (E_bound _).1

/-- For `1 ≤ k ≤ x`, express both bounds for the scaled sum using the same
logarithms as the unscaled bound. -/
private theorem T_div_bounds {x k : ℝ} (hk : 1 ≤ k) (hkx : k ≤ x) :
    x / k * (Real.log x - Real.log k) - x / k - (Real.log x - Real.log k) + 1 ≤ T (x / k) ∧
      T (x / k) ≤ x / k * (Real.log x - Real.log k) - x / k + (Real.log x - Real.log k) + 1 := by
  have hk0 := zero_lt_one.trans_le hk
  rw [← Real.log_div (hk0.trans_le hkx).ne' hk0.ne']
  exact T_bounds ((one_le_div hk0).mpr hkx)

/-- Factor the last logarithm into the three terms used by the slope. -/
private theorem log_thirty : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num only,
    Real.log_mul (by norm_num only) (by norm_num only),
    Real.log_mul (by norm_num only) (by norm_num only)]

/-- At `x ≥ 30` all five scaled arguments are at least one. The signed combination
of the integral estimates leaves the constant `-1` and two copies of `log 30`
in the error, giving the endpoint constants `5` and `-7`. -/
private theorem U_bounds {x : ℝ} (hx : 30 ≤ x) :
    chebyshevSlope * x - 5 * Real.log x + 5 ≤ U x ∧
      U x ≤ chebyshevSlope * x + 5 * Real.log x - 7 := by
  have h1 := T_bounds (show 1 ≤ x by linarith only [hx])
  have h2 := T_div_bounds (k := 2) (by norm_num only) (by linarith only [hx] : 2 ≤ x)
  have h3 := T_div_bounds (k := 3) (by norm_num only) (by linarith only [hx] : 3 ≤ x)
  have h5 := T_div_bounds (k := 5) (by norm_num only) (by linarith only [hx] : 5 ≤ x)
  have h30 := T_div_bounds (by norm_num only) hx
  rw [log_thirty] at h30
  unfold chebyshevSlope U
  constructor
  · linarith only [h1.1, h2.2, h3.2, h5.2, h30.1, Real.log_two_gt_d9, Real.log_three_gt_d9,
      Real.log_five_gt_d9]
  · linarith only [h1.2, h2.1, h3.1, h5.1, h30.2, Real.log_two_gt_d9, Real.log_three_gt_d9,
      Real.log_five_gt_d9]

/-- The unconditional five-term lower bound for `psi` on `x ≥ 30`.
The periodic floor mask lies in `[0, 1]`, so its Mangoldt sum is bounded by `psi`. -/
theorem psi_lower_fiveTerm {x : ℝ} (hx : 30 ≤ x) :
    chebyshevSlope * x - 5 * Real.log x + 5 ≤ Chebyshev.psi x :=
  (U_bounds hx).1.trans (psi_ge_weighted x)

/-- The unconditional five-term upper bound for the scale-six increment of `psi`.
The mask is one for quotients from 1 to 5. Retaining the constant term gives `-7`. -/
theorem psi_diff_upper_fiveTerm {x : ℝ} (hx : 30 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ chebyshevSlope * x + 5 * Real.log x - 7 :=
  (psi_diff_le_weighted x).trans (U_bounds hx).2

/-- A linear lower bound for the main term at any positive `x`. Taking the tangent
to the logarithm at `2^k` and using the rational slope enclosure gives one formula
for both the prime-counting and theta lower bounds. -/
theorem fiveTerm_tangent_lower {x : ℝ} (hx : 0 < x) (k : ℕ) :
    92129 / 100000 * x - 5 * (k * (7 / 10 : ℝ) + x / 2 ^ k - 1) + 5 ≤
      chebyshevSlope * x - 5 * Real.log x + 5 := by
  have hp : (0 : ℝ) < 2 ^ k := pow_pos zero_lt_two k
  have ht := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne', Real.log_pow] at ht
  have hlog : Real.log 2 ≤ 7 / 10 := by linarith only [Real.log_two_lt_d9]
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
  have hs := mul_le_mul_of_nonneg_right chebyshevSlope_bounds.1 hx.le
  linarith only [ht, hmul, hs]

end PseudoPrime.AnalyticNumberTheory.Arithmetic
