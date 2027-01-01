/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import PseudoPrime.PrimeTestBounds.MillerRabin.ProfileExpTicks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith

/-! # Fixed-point bounds for shifted half-point residues -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At every half-shift the signed approximation has an absolute error
of at most two trillionths, including all the rounded squarings. -/
private theorem half_exp_error (x : ℚ) (hx : |x| ≤ 10 / 3) :
    |Real.exp (x : ℝ) - (halfExpTick x : ℝ)| ≤ 2 / 10 ^ 12 := by
  apply half_exp_tick_error
  simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hx

/-- Evaluate a signed sum of half-shift exponentials using one 14-term
seed per rational argument. The same sum bounds the
cosine residue and the pole term in the linear comparison. -/
@[expose]
public def quarterHalfApprox {n : ℕ} (c v : Fin n → ℚ) : ℚ :=
  ∑ i, c i * halfExpTick (v i)

/-- If the absolute weights sum to at most two and all arguments lie in
[-10/3,10/3], the approximation errors cost at most four trillionths in total. -/
private theorem half_sum_error {n : ℕ} (c v : Fin n → ℚ) (hc : ∑ i, |c i| ≤ 2)
    (hv : ∀ i, |v i| ≤ 10 / 3) :
    |(∑ i, (c i : ℝ) * Real.exp (v i : ℝ)) - (quarterHalfApprox c v : ℝ)| ≤ 4 / 10 ^ 12 := by
  have hcR : (∑ i, |(c i : ℝ)|) ≤ 2 := by
    simpa only [Rat.cast_sum, Rat.cast_abs, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hc
  simp only [quarterHalfApprox, Rat.cast_sum, Rat.cast_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs (s := Finset.univ) _).trans ?_
  have h (i : Fin n) :=
    mul_le_mul_of_nonneg_left (half_exp_error (v i) (hv i)) (abs_nonneg (c i : ℝ))
  simp only [abs_mul]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)).trans ?_
  rw [← Finset.sum_mul]
  exact
    (mul_le_mul_of_nonneg_right hcR (by norm_num only : (0 : ℝ) ≤ 2 / 10 ^ 12)).trans
      (by norm_num only)

/-- Enclose the real weighted sum using rational endpoints with room for
the uniform error. Both signs of the half-shifts use this same implication. -/
public theorem quarter_half_sum_bounds {n : ℕ} (c v : Fin n → ℚ) {l u : ℚ} (hc : ∑ i, |c i| ≤ 2)
    (hv : ∀ i, |v i| ≤ 10 / 3)
    (hq : quarterHalfApprox c v ∈ Set.Icc (l + 4 / 10 ^ 12) (u - 4 / 10 ^ 12)) :
    (∑ i, (c i : ℝ) * Real.exp (v i : ℝ)) ∈ Set.Icc (l : ℝ) (u : ℝ) := by
  have he := abs_le.mp (half_sum_error c v hc hv)
  have hl := (Rat.cast_le (K := ℝ)).mpr hq.1
  have hu := (Rat.cast_le (K := ℝ)).mpr hq.2
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at hl hu
  exact ⟨by linarith only [he.1, hl], by linarith only [he.2, hu]⟩

/-- A rational lower estimate with the individual error allowance transfers
to the real exponential. This is needed only at the two central arguments. -/
private theorem half_exp_lower {x a : ℚ} (hx : |x| ≤ 10 / 3)
    (ha : a + 2 / 10 ^ 12 ≤ halfExpTick x) : (a : ℝ) ≤ Real.exp (x : ℝ) := by
  have hr := (Rat.cast_le (K := ℝ)).mpr ha
  simp only [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at hr
  linarith only [hr, (abs_le.mp (half_exp_error x hx)).1]

/-- Both frequency tables have centre 21/8. Half of this common shift
contributes one factor to each of the two linear sums in the residue. -/
public theorem quarter_center_exp_lower :
    (0.269146348 : ℝ) ≤ Real.exp (-21 / 16) ∧ (3.715450737 : ℝ) ≤ Real.exp (21 / 16) := by
  have hn :=
    half_exp_lower (x := -21 / 16) (a := 0.269146348) (by decide +kernel) (by decide +kernel)
  have hp :=
    half_exp_lower (x := 21 / 16) (a := 3.715450737) (by decide +kernel) (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_ofScientific] using
    And.intro hn hp

end PseudoPrime.PrimeTestBounds.MillerRabin
