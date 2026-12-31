/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterProfile663
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCombinedEuler137

/-! # Middle support of the section 137 combined Euler profile -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The degree-twelve Taylor minorant of the middle profile. -/
private noncomputable def middlePoly (u : ℝ) : ℝ :=
  -9.917282 - 5.446822 * (0.086 + u) + 3.549579 * (0.086 + u) ^ 2 +
    250 * (21 / 8 - u) ^ 5 * (∑ k ∈ Finset.range 8, ((11 / 5) * u) ^ k / k.factorial)

/-- A nonnegative Taylor sum increases with the argument and with the
number of terms. We only need one term on the left and five on the right. -/
private theorem lower_terms {x z : ℝ} {n : ℕ} (hz : 0 ≤ z) (hx : z ≤ x) (hn : n ≤ 8) :
    (∑ k ∈ Finset.range n, z ^ k / k.factorial) ≤ ∑ k ∈ Finset.range 8, x ^ k / k.factorial := by
  refine le_trans (b := ∑ k ∈ Finset.range n, x ^ k / k.factorial) ?_ ?_
  · exact
      Finset.sum_le_sum fun k _ ↦
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hz hx k) (Nat.cast_nonneg _)
  · exact
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun k _ _ ↦
        div_nonneg (pow_nonneg (hz.trans hx) k) (Nat.cast_nonneg _)

/-- On the last half unit the exponential argument is at least 9/2.
Its first five Taylor terms already give a lower bound of 46. -/
private theorem right_terms {u : ℝ} (h : 21 / 8 - u ≤ 1 / 2) :
    46 ≤ ∑ k ∈ Finset.range 8, ((11 / 5 : ℝ) * u) ^ k / k.factorial := by
  refine
    le_trans ?_
      (lower_terms (n := 5) (z := 9 / 2) (by norm_num only) (by linarith only [h]) (by decide))
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]

/-- For y nonnegative, the tangent to x^5 at x = 1 applied at x = 8y
gives the required linear bound. The quadratic factor handles equality. -/
private theorem fifth_lower {y : ℝ} (hy : 0 ≤ y) : 14 * y - 7 / 5 ≤ 250 * y ^ 5 * 46 := by
  have h : 0 ≤ 8 * y := mul_nonneg (by norm_num only) hy
  have hp : 0 ≤ (8 * y) ^ 3 + 2 * (8 * y) ^ 2 + 3 * (8 * y) + 4 := by
    linarith only [h, sq_nonneg (8 * y), pow_nonneg h 3]
  have ht := mul_nonneg (sq_nonneg (8 * y - 1)) hp
  linarith only [ht, pow_nonneg hy 5]

/-- The forward term dominates the same line on both sides of the cut.
At distance at least 1/2 it suffices to retain only the constant term. -/
private theorem forward_lower {u : ℝ} (hu : u ∈ Set.Icc 1 (21 / 8)) :
    14 * (21 / 8 - u) - 7 / 5 ≤
      250 * (21 / 8 - u) ^ 5 * (∑ k ∈ Finset.range 8, ((11 / 5) * u) ^ k / k.factorial) := by
  have hy := sub_nonneg.mpr hu.2
  have ha := mul_nonneg (by norm_num only : (0 : ℝ) ≤ 250) (pow_nonneg hy 5)
  by_cases h : 21 / 8 - u ≤ 1 / 2
  · exact (fifth_lower hy).trans (mul_le_mul_of_nonneg_left (right_terms h) ha)
  · have hx : (0 : ℝ) ≤ 11 / 5 * u := by linarith only [hu.1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower_terms (n := 1) le_rfl hx (by decide)) ha)
    have hp := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 1 / 2) (lt_of_not_ge h).le 4
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    linarith only [hy, mul_le_mul_of_nonneg_right hp hy]

/-- The quadratic is bounded from below by 7/5 minus 14 times the distance
to 21/8. Adding the forward lower bound proves the full middle interval. -/
private theorem middle_nonneg {u : ℝ} (hu : u ∈ Set.Icc 1 (21 / 8)) : 0 ≤ middlePoly u := by
  unfold middlePoly
  linarith only [forward_lower hu, sub_nonneg.mpr hu.2, sq_nonneg (21 / 8 - u)]

/-- On the unknown support, the combined profile is nonnegative at every
relative logarithm. The forward term vanishes above the main cutoff. -/
theorem quarter_profile_nonneg_663 {r u : ℝ} (hr : 328 ≤ r) (hu : 0 ≤ u) :
    0 ≤
      quarterProfile663 (2 * Real.log r + u) + if u ≤ 21 / 8 then quarterForward663 r u else 0 := by
  by_cases h : u ≤ 21 / 8
  · rw [ite_eq_left h]
    by_cases h₁ : u ≤ 1
    · exact quarter_profile_low_663 hr ⟨hu, h₁⟩
    · exact
        (middle_nonneg ⟨(lt_of_not_ge h₁).le, h⟩).trans
          (quarter_profile_middle_lower hr ⟨(lt_of_not_ge h₁).le, h⟩)
  · rw [ite_eq_right h, add_zero]
    exact (quarter_profile_beyond_663 hr (lt_of_not_ge h).le).le

/-- The common Euler coefficient loses only four copies of the reflected
profile on the unknown support, by nonnegativity of the combined weight. -/
theorem quarter_profile_euler_663 {r u a : ℝ} (hr : 328 ≤ r) (hu : 0 ≤ u) (ha : a ∈ Set.Icc 0 4) :
    let g := quarterProfile663 (2 * Real.log r + u)
    let f := (if u ≤ 21 / 8 then quarterForward663 r u else 0)
    (-4) * g ≤ (4 - a) * f - a * g := by
  intro g f
  have h := common_euler_lower ha.1 ha.2 f g
  have hfg : 0 ≤ f + g := by
    rw [add_comm]
    exact quarter_profile_nonneg_663 hr hu
  rw [max_eq_left (neg_nonpos.mpr hfg), mul_zero, sub_zero] at h
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
