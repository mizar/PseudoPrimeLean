/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevLinearBound
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevLcmBounds
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowPrefix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds on the initial Chebyshev error -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- On the nonnegative axis the absolute error of psi is at most its
argument. Use nonnegativity and the existing global linear upper bound.
This gives a convenient uniform estimate on every bounded interval. -/
theorem psi_error_le_self {x : ℝ} (hx : 0 ≤ x) : |Chebyshev.psi x - x| ≤ x := by
  rw [abs_le]
  constructor
  · linarith only [Chebyshev.psi_nonneg x]
  · linarith only [psi_le_111 hx, hx]

/-- For positive x the normalized error is at most its square root.
Divide the linear estimate and cancel a factor using the square root
identity. This controls an initial range without an integer search. -/
theorem psi_error_div_le_sqrt {x : ℝ} (hx : 0 < x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ Real.sqrt x := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hx), ← sq, Real.sq_sqrt hx.le]
  exact psi_error_le_self hx.le

/-- For x at least one and at most b, the difference of the square
roots times the square root of two is at most b minus x. Factor the
difference of the squares. This moves the lower psi test to b. -/
private theorem psi_initial_shift {x b : ℝ} (hx : 1 ≤ x) (hb : x ≤ b) :
    Real.sqrt 2 * (Real.sqrt b - Real.sqrt x) ≤ b - x := by
  have hs : Real.sqrt 2 ≤ Real.sqrt b + Real.sqrt x := by
    have h := Real.one_le_sqrt.mpr hx
    linarith only [h, Real.sqrt_le_sqrt hb,
      Real.sqrt_le_iff.mpr
        (show 0 ≤ (2 : ℝ) ∧ 2 ≤ (2 : ℝ) ^ 2 from ⟨by norm_num only, by norm_num only⟩)]
  have h0 := zero_le_one.trans hx
  have hd := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (Real.sqrt_le_sqrt hb))
  linarith only [hd, Real.sq_sqrt h0, Real.sq_sqrt (h0.trans hb)]

/-- To prove the lower estimate on an interval starting at a, take a
lower bound A for psi at a and check the squared error at the right
endpoint. Monotonicity and the square root shift cover every real x. -/
private theorem psi_initial_cell {a b A x : ℝ} (hx : 1 ≤ x) (ha : a ≤ x) (hb : x ≤ b)
    (hp : A ≤ Chebyshev.psi a) (hs : (b - A) ^ 2 ≤ 2 * b) :
    x - Chebyshev.psi x ≤ Real.sqrt 2 * Real.sqrt x := by
  have he := Real.le_sqrt_of_sq_le hs
  rw [Real.sqrt_mul (by norm_num only : (0 : ℝ) ≤ 2)] at he
  linarith only [he, psi_initial_shift hx hb, hp.trans (Chebyshev.psi_mono ha)]

/-- On the interval from two to eleven, five exact least common multiple
comparisons bound the negative error by the square root of twice x.
Use a small power only at the two endpoints where one power is too coarse. -/
private theorem psi_initial_lower {x : ℝ} (hl : 2 ≤ x) (hr : x ≤ 11) :
    x - Chebyshev.psi x ≤ Real.sqrt 2 * Real.sqrt x := by
  have hx : 1 ≤ x := by linarith only [hl]
  rcases le_total x 3 with hb | h3
  · apply psi_initial_cell (A := 3 / 5) hx hl hb _ (by norm_num only)
    have h :=
      (psi_bounds_of_lcm_pow_two_scaled (n := 2) (k := 1) (q := 1) (by decide +kernel)
          (by decide +kernel)).1
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at h
    linarith only [h, Real.log_two_gt_d9]
  rcases le_total x 4 with hb | h4
  · apply psi_initial_cell (A := 4 / 3) hx h3 hb _ (by norm_num only)
    have h :=
      (psi_bounds_of_lcm_pow_two_scaled (n := 3) (k := 2) (q := 1) (by decide +kernel)
          (by decide +kernel)).1
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at h
    linarith only [h, Real.log_two_gt_d9]
  rcases le_total x 5 with hb | h5
  · apply psi_initial_cell (A := 2) hx h4 hb _ (by norm_num only)
    have h :=
      (psi_bounds_of_lcm_pow_two_scaled (n := 4) (k := 3) (q := 1) (by decide +kernel)
          (by decide +kernel)).1
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at h
    linarith only [h, Real.log_two_gt_d9]
  rcases le_total x 8 with hb | h8
  · apply psi_initial_cell (A := 4) hx h5 hb _ (by norm_num only)
    have h :=
      (psi_bounds_of_lcm_pow_two_scaled (n := 5) (k := 29) (q := 5) (by decide +kernel)
          (by decide +kernel)).1
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h, Real.log_two_gt_d9]
  apply psi_initial_cell (A := 13 / 2) hx h8 hr _ (by norm_num only)
  have h :=
    (psi_bounds_of_lcm_pow_two_scaled (n := 8) (k := 19) (q := 2) (by decide +kernel)
        (by decide +kernel)).1
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h, Real.log_two_gt_d9]

/-- For real x between two and eleven, the upper error is at most
the square root of twice x. Compare the global linear bound with the
square root using the upper endpoint eleven. -/
private theorem psi_initial_upper {x : ℝ} (hl : 2 ≤ x) (hr : x ≤ 11) :
    Chebyshev.psi x - x ≤ Real.sqrt 2 * Real.sqrt x := by
  have hx := (two_pos.trans_le hl).le
  have hs : Real.sqrt x ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num only, by linarith only [hr]⟩
  have hh : 11 / 100 * Real.sqrt x ≤ Real.sqrt 2 := by
    linarith only [hs, Real.one_le_sqrt.mpr (by norm_num only : (1 : ℝ) ≤ 2)]
  have he := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg x)
  linarith only [he, psi_le_111 hx, Real.sq_sqrt hx]

/-- For every real x in the half-open interval from one to 101, the
absolute psi error is at most the square root of twice x. Use the
linear estimate to two, five small cells to eleven and the existing
joint Chebyshev certificate from eleven onward. -/
theorem psi_error_le_sqrt_two_initial {x : ℝ} (hx : 1 ≤ x) (hr : x < 101) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ Real.sqrt 2 := by
  have hx0 := zero_lt_one.trans_le hx
  rcases le_total x 2 with ht | ht
  · exact (psi_error_div_le_sqrt hx0).trans (Real.sqrt_le_sqrt ht)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hx0)]
  rcases le_total x 11 with he | he
  · rw [abs_le]
    exact ⟨by linarith only [psi_initial_lower ht he], psi_initial_upper ht he⟩
  have ho := Real.one_le_sqrt.mpr (by norm_num only : (1 : ℝ) ≤ 2)
  rcases lt_or_ge x 17 with h | h
  · exact
      (JointChebyshev.low_prefix.2.1 x he h).trans
        (mul_le_mul_of_nonneg_right (by linarith only [ho]) (Real.sqrt_nonneg x))
  exact
    (JointChebyshev.low_prefix.2.2 x h hr).trans
      (mul_le_mul_of_nonneg_right (by linarith only [ho]) (Real.sqrt_nonneg x))

end PseudoPrime.AnalyticNumberTheory.Arithmetic
