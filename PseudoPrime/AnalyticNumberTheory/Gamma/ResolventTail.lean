/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.RationalResolventApproximation
public import PseudoPrime.Analysis.SignedFiniteErrorBounds
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import PseudoPrime.Analysis.GammaCriticalLineTail
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-! # Gamma resolvent domination outside the compact certificate interval

A positive shifted polynomial certifies the rational tail. Exponential decay of the
Gamma function then proves strict domination for every ordinate of absolute value at least 16.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- Product of the eight nonzero-weight resolvent denominators after the shift t² = 256+v.
Each factor is positive when v is nonnegative; clearing this product preserves inequalities. -/
private noncomputable def gammaResolventTailDenominator (v : ℝ) : ℝ :=
  (v + 102521 / 400) * (v + 6416 / 25) * (v + 257) * (v + 25889 / 100) * (v + 26129 / 100) *
    (v + 6656 / 25) *
    (v + 1105 / 4) *
    (v + 305)

/-- Exact shifted numerator of D(v)((1+t²)g(t)-1/40000), with t²=256+v.
All nine rational coefficients are positive. This polynomial certifies the entire tail. -/
private noncomputable def gammaResolventTailPolynomial (v : ℝ) : ℝ :=
  (76277113601902963304763227788093 / 390625000000000 : ℝ) +
    (1402441690973268381882593965912179 / 250000000000000000 : ℝ) * v ^ 1 +
    (69008322389729256463867772080547 / 1000000000000000000 : ℝ) * v ^ 2 +
    (58900955600711549955978995219 / 125000000000000000 : ℝ) * v ^ 3 +
    (385798506767837936856371163 / 200000000000000000 : ℝ) * v ^ 4 +
    (18941040900330114070871 / 4000000000000000 : ℝ) * v ^ 5 +
    (129163008438599753 / 20000000000000 : ℝ) * v ^ 6 +
    (1514907016671 / 400000000000 : ℝ) * v ^ 7 +
    (50023 / 2000000000 : ℝ) * v ^ 8

/-- For a nonnegative shift v=t²-256, clearing the resolvent denominators yields the
explicit degree-eight polynomial. Rational normalization and a ring identity verify every
coefficient; no numerical approximation or external certificate is trusted. -/
private theorem gammaResolvent_tail_identity (t : ℝ) (v : ℝ) (ht : t ^ 2 = 256 + v) (hv : 0 ≤ v) :
    gammaResolventTailDenominator v * ((1 + t ^ 2) * gammaResolventMajorant t - 1 / 40000) =
      gammaResolventTailPolynomial v := by
  simp only [gammaResolventMajorant, gammaResolventCoefficients, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  rw [ht]
  norm_num only
  have peel (x d a b y : ℝ) (hd : d ≠ 0) :
    x * d * (a * (b / d) + y) = x * (a * b) + d * (x * y) := by
    rw [mul_add, mul_assoc x d, mul_left_comm d a, mul_div_cancel₀ _ hd, mul_comm x d,
      mul_assoc d x]
  let d0 : ℝ := 121 / 400 + (256 + v)
  let d1 : ℝ := 16 / 25 + (256 + v)
  let d2 : ℝ := 1 + (256 + v)
  let d3 : ℝ := 289 / 100 + (256 + v)
  let d4 : ℝ := 529 / 100 + (256 + v)
  let d5 : ℝ := 256 / 25 + (256 + v)
  let d6 : ℝ := 81 / 4 + (256 + v)
  let d7 : ℝ := 49 + (256 + v)
  have he : gammaResolventTailDenominator v = d7 * d6 * d5 * d4 * d3 * d2 * d1 * d0 := by
    dsimp only [gammaResolventTailDenominator, d0, d1, d2, d3, d4, d5, d6, d7]
    ring
  have h0 : d0 ≠ 0 := by
    dsimp only [d0]; linarith only [hv]
  have h1 : d1 ≠ 0 := by
    dsimp only [d1]; linarith only [hv]
  have h2 : d2 ≠ 0 := by
    dsimp only [d2]; linarith only [hv]
  have h3 : d3 ≠ 0 := by
    dsimp only [d3]; linarith only [hv]
  have h4 : d4 ≠ 0 := by
    dsimp only [d4]; linarith only [hv]
  have h5 : d5 ≠ 0 := by
    dsimp only [d5]; linarith only [hv]
  have h6 : d6 ≠ 0 := by
    dsimp only [d6]; linarith only [hv]
  have h7 : d7 ≠ 0 := by
    dsimp only [d7]; linarith only [hv]
  simp only [zero_mul, zero_add, add_zero]
  rw [he, mul_sub, mul_left_comm _ (1 + (256 + v)), peel _ _ _ _ _ h0, peel _ _ _ _ _ h1,
    peel _ _ _ _ _ h2, peel _ _ _ _ _ h3, peel _ _ _ _ _ h4, peel _ _ _ _ _ h5, peel _ _ _ _ _ h6,
    mul_left_comm d7 (-(332457 / 4000000 : ℝ)), mul_div_cancel₀ _ h7]
  dsimp only [gammaResolventTailPolynomial, d0, d1, d2, d3, d4, d5, d6, d7]
  ring

/-- At nonnegative v all eight shifted denominators are positive, so their product is
positive. This permits division in the rational tail comparison. -/
private theorem gammaResolvent_tail_denominator_pos {v : ℝ} (hv : 0 ≤ v) :
    0 < gammaResolventTailDenominator v := by
  dsimp only [gammaResolventTailDenominator]
  repeat' apply mul_pos
  all_goals exact add_pos_of_nonneg_of_pos hv (by norm_num only)

/-- At nonnegative v the shifted polynomial is strictly positive: its constant coefficient
is positive and all remaining coefficient-times-power terms are nonnegative. -/
private theorem gammaResolvent_tail_polynomial_pos {v : ℝ} (hv : 0 ≤ v) :
    0 < gammaResolventTailPolynomial v := by
  dsimp only [gammaResolventTailPolynomial]
  repeat' apply add_pos_of_pos_of_nonneg
  · norm_num only
  all_goals exact mul_nonneg (by norm_num only) (pow_nonneg hv _)

/-- If t²≥256, the scaled signed resolvent (1+t²)g(t) exceeds 1/40000.
Use the shifted polynomial identity and positivity of its denominator and numerator.
This lower bound supplies the rational side of Gamma domination on the tail. -/
theorem gammaResolvent_scaled_gt_of_sq_ge_256 {t : ℝ} (ht : 256 ≤ t ^ 2) :
    (1 / 40000 : ℝ) < (1 + t ^ 2) * gammaResolventMajorant t := by
  have hv : 0 ≤ t ^ 2 - 256 := sub_nonneg.mpr ht
  have he := gammaResolvent_tail_identity t (t ^ 2 - 256) (by ring) hv
  have hd := gammaResolvent_tail_denominator_pos hv
  have hp := gammaResolvent_tail_polynomial_pos hv
  have hm : 0 < (1 + t ^ 2) * gammaResolventMajorant t - 1 / 40000 :=
    (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hp)
  exact sub_pos.mp hm

/-- At every |t|≥16 the signed rational resolvent strictly dominates the Gamma norm
on the line Re s=1/2. Compare their scaled bounds and cancel the positive factor 1+t².
Only the compact interval remains for the global Gamma majorant certificate. -/
theorem norm_Gamma_half_lt_resolvent_of_abs_ge_16 {t : ℝ} (ht : 16 ≤ |t|) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + Complex.I * t)‖ < gammaResolventMajorant t := by
  have hs : (256 : ℝ) ≤ t ^ 2 := by nlinarith only [ht, sq_abs t]
  have h :=
    (Analysis.scaled_Gamma_half_add_I_lt_of_abs_ge_sixteen ht).trans
      (gammaResolvent_scaled_gt_of_sq_ge_256 hs)
  exact (mul_lt_mul_iff_right₀ (by nlinarith only [sq_nonneg t] : 0 < 1 + t ^ 2)).mp h

/-- A Gamma domination certificate on |t|≤16 extends to every real ordinate.
The rational and exponential tail estimates supply the complementary interval,
so the zero-mass comparison only needs the compact certificate as input. -/
theorem norm_Gamma_half_le_resolvent_of_compact
    (h :
      ∀ t : ℝ, |t| ≤ 16 → ‖Complex.Gamma ((1 / 2 : ℂ) + Complex.I * t)‖ ≤ gammaResolventMajorant t)
    (t : ℝ) : ‖Complex.Gamma ((1 / 2 : ℂ) + Complex.I * t)‖ ≤ gammaResolventMajorant t := by
  by_cases ht : |t| ≤ 16
  · exact h t ht
  · exact (norm_Gamma_half_lt_resolvent_of_abs_ge_16 (le_of_not_ge ht)).le

end PseudoPrime.AnalyticNumberTheory.Gamma
