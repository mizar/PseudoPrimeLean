/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.WeightedMangoldt
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevBounds

/-! # Explicit square-root cost for higher prime powers -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- A uniform linear upper bound for `psi` gives a three-root bound for `psi - theta`.
Apply the Costa-Pereira inequality before substituting the linear envelope.
Keeping all three powers permits sharper scale-dependent prime-power budgets. -/
theorem psi_sub_theta_le_roots {C x : ℝ} (hx : 0 ≤ x)
    (hpsi : ∀ t : ℝ, 0 ≤ t → Chebyshev.psi t ≤ C * t) :
    Chebyshev.psi x - Chebyshev.theta x ≤
      C * (Real.sqrt x + x ^ (1 / 3 : ℝ) + x ^ (1 / 5 : ℝ)) := by
  have h2 := hpsi (x ^ ((2 : ℝ)⁻¹)) (Real.rpow_nonneg hx _)
  have h3 := hpsi (x ^ ((3 : ℝ)⁻¹)) (Real.rpow_nonneg hx _)
  have h5 := hpsi (x ^ ((5 : ℝ)⁻¹)) (Real.rpow_nonneg hx _)
  have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [Real.sqrt_eq_rpow]
  norm_num only [one_div] at h2 h3 h5 h ⊢
  linarith only [h, h2, h3, h5]

/-- For complementary exponents summing to one half, a lower bound for one
power gives the corresponding comparison of the other with the square root. -/
private theorem root_ratio_le {x a b c : ℝ} (hx : 0 < x) (h : c ≤ x ^ b) (hab : b + a = 1 / 2) :
    c * x ^ a ≤ Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, ← hab, Real.rpow_add hx]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le a)

/-- Above 32, the sixth root exceeds `5/3`. Multiplying by the cube root
bounds its contribution to the three-root estimate. -/
private theorem cube_root_le_three_fifths_sqrt {x : ℝ} (hx : 32 ≤ x) :
    x ^ (1 / 3 : ℝ) ≤ (3 / 5 : ℝ) * Real.sqrt x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hr : (5 / 3 : ℝ) ≤ x ^ ((6 : ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num only) hx0.le (by norm_num only)).2
    norm_num only [Real.rpow_ofNat]
    linarith only [hx]
  linarith only [root_ratio_le (a := 1 / 3) hx0 hr (by norm_num only)]

/-- Above 32, compare `(5/2)^10` with the cube of the argument. The resulting
three-tenths power bound leaves two fifths of the square-root budget. -/
private theorem fifth_root_le_two_fifths_sqrt {x : ℝ} (hx : 32 ≤ x) :
    x ^ (1 / 5 : ℝ) ≤ (2 / 5 : ℝ) * Real.sqrt x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hr : (5 / 2 : ℝ) ≤ x ^ (3 / 10 : ℝ) := by
    rw [show (3 / 10 : ℝ) = ((3 : ℕ) : ℝ) * (10 : ℝ)⁻¹ by norm_num only [Nat.cast_ofNat],
      Real.rpow_natCast_mul hx0.le]
    apply
      (Real.le_rpow_inv_iff_of_pos (by norm_num only) (pow_nonneg hx0.le 3)
          (by norm_num only : (0 : ℝ) < 10)).2
    rw [Real.rpow_ofNat]
    exact le_trans (by norm_num only) (pow_le_pow_left₀ (by norm_num only) hx 3)
  linarith only [root_ratio_le (a := 1 / 5) hx0 hr (by norm_num only)]

/-- Below 32 the fifth root contributes no prime powers. For `x ≥ 1`, both
remaining terms are bounded by the value of psi at the square root. -/
private theorem psi_sub_theta_below_32 {x : ℝ} (hx : 1 ≤ x) (hsmall : x < 32) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 2 * Chebyshev.psi (Real.sqrt x) := by
  have h5 : x ^ ((5 : ℝ)⁻¹) < 2 := by
    apply
      (Real.rpow_inv_lt_iff_of_pos (zero_le_one.trans hx) (by norm_num only)
          (by norm_num only : (0 : ℝ) < 5)).2
    simpa only [Real.rpow_ofNat, show (2 : ℝ) ^ (5 : ℕ) = 32 by norm_num only] using hsmall
  have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [Chebyshev.psi_eq_zero_of_lt_two h5, add_zero] at h
  rw [Real.sqrt_eq_rpow, one_div, two_mul]
  exact
    h.trans
      (add_le_add_right
        (Chebyshev.psi_mono (Real.rpow_le_rpow_of_exponent_le hx (by norm_num only))) _)

/-- A uniform linear psi bound costs at most twice its coefficient in the
higher-prime-power mass for `x ≥ 1`. Evaluating it at one gives the sign of `C`.
Below 32 use monotonicity. Above that cutoff the smaller roots fit one square root. -/
theorem psi_sub_theta_le_twice_linear_sqrt {C x : ℝ} (hx : 1 ≤ x)
    (hpsi : ∀ t : ℝ, 0 ≤ t → Chebyshev.psi t ≤ C * t) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 2 * C * Real.sqrt x := by
  rw [mul_assoc]
  rcases lt_or_ge x 32 with hs | hs
  · exact
      (psi_sub_theta_below_32 hx hs).trans
        (mul_le_mul_of_nonneg_left (hpsi _ (Real.sqrt_nonneg x)) zero_le_two)
  · have hC : 0 ≤ C := by
      simpa only [mul_one] using (Chebyshev.psi_nonneg 1).trans (hpsi 1 zero_le_one)
    refine (psi_sub_theta_le_roots (zero_le_one.trans hx) hpsi).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hC
    linarith only [cube_root_le_three_fifths_sqrt hs, fifth_root_le_two_fifths_sqrt hs]

/-- For x at least one, higher prime powers have Mangoldt mass at most `6 sqrt x`.
Apply the common linear psi bound to the two-coefficient Costa-Pereira estimate.
No RH or finite prime table is needed. -/
theorem psi_sub_theta_le_six_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 6 * Real.sqrt x := by
  have h := psi_sub_theta_le_twice_linear_sqrt hx (C := 3) (fun _ ht ↦ psi_le_three ht)
  simpa only [show (2 : ℝ) * 3 = 6 by norm_num only] using h

/-- If all weights up to `x` are at most `u`, twice the weighted nonprime mass
is at most `2u` times the exact difference of psi and theta. Termwise comparison
needs only nonnegativity of the Mangoldt function, so the weights may be signed.
This applies to both unconditional and certificate-based square-root bounds. -/
theorem composite_weight_le_psi_sub_theta {x u : ℝ} (w : ℕ → ℝ)
    (hw : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊, w n ≤ u) :
    (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬n.Prime),
        2 * ArithmeticFunction.vonMangoldt n * w n) ≤
      2 * u * (Chebyshev.psi x - Chebyshev.theta x) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [mul_right_comm]
  exact
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hw n (Finset.mem_filter.mp hn).1) zero_le_two)
      ArithmeticFunction.vonMangoldt_nonneg

/-- For x ≥ 1 and arbitrary real weights at most 1/3, twice the weighted
nonprime Mangoldt mass is at most 4sqrt x. Compare termwise and use the exact
psi-theta decomposition. This is the cubic higher-prime-power defect interface. -/
theorem composite_mangoldt_weight_le_four_sqrt {x : ℝ} (hx : 1 ≤ x) (w : ℕ → ℝ)
    (hw : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊, w n ≤ 1 / 3) :
    (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬n.Prime),
        2 * ArithmeticFunction.vonMangoldt n * w n) ≤
      4 * Real.sqrt x := by
  linarith only [composite_weight_le_psi_sub_theta w hw, psi_sub_theta_le_six_sqrt hx]

end PseudoPrime.AnalyticNumberTheory.Arithmetic
