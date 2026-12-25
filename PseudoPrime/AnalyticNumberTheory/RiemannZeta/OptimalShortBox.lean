/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.RoundedEulerProduct
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGrouped64
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBoxes
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBoxes

/-! # Root boxes with order-64 corrections for the optimal sinc estimate -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Evaluate the grouped sum on the critical line at height t. -/
noncomputable def shortFinite (N : ℕ) (t : ℝ) : ℂ :=
  emGrouped64 (↑(1 / 2 : ℝ) + ↑t * Complex.I) N

/-- Add the analytic remainder to the finite error at either endpoint. -/
private theorem short_error {N : ℕ} (hn : 128 ≤ N) (hm : N ≤ 1600) {t : ℝ} {f : ℚ}
    (ht : |t| + 64 ≤ 4 * (N : ℝ)) {p : ℚ × ℚ}
    (h : ‖shortFinite N t - Analysis.rationalComplexCast p‖ ≤ (f : ℝ)) :
    ‖riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I) - Analysis.rationalComplexCast p‖ ≤
      ((1 / 10 ^ 11 + f : ℚ) : ℝ) := by
  rw [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (shortFinite N t) _).trans (add_le_add ?_ h)
  apply zeta_grouped_64_error _ hn hm
  · simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, zero_mul, add_zero, zero_add] using ht
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero]

/-- For centers between 14 and 5999, enclosures of the two finite sums
and a successful dot test imply a critical-line zero within one millionth.
The short Hardy phase comparison converts the dot test into a sign change. -/
theorem zero_of_short_box {r f : ℚ} {N : ℕ} {p q : ℚ × ℚ} (hn : 128 ≤ N) (hm : N ≤ 1600)
    (hr : 14 ≤ (r : ℝ)) (hu : (r : ℝ) ≤ 5999) (ht : (r : ℝ) + 65 ≤ 4 * (N : ℝ))
    (ha : ‖shortFinite N (r - 1 / 1000000) - Analysis.rationalComplexCast p‖ ≤ (f : ℝ))
    (hb : ‖shortFinite N (r + 1 / 1000000) - Analysis.rationalComplexCast q‖ ≤ (f : ℝ))
    (hd : boxDot p q (1 / 10 ^ 11 + f) = true) :
    ∃ t ∈ Set.Ioo ((r : ℝ) - 1 / 1000000) ((r : ℝ) + 1 / 1000000),
      riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I) = 0 := by
  have h₁ :=
    short_error hn hm
      (by
        rw [← le_sub_iff_add_le]
        exact abs_le.mpr (by constructor <;> linarith only [hr, ht]))
      ha
  have h₂ :=
    short_error hn hm
      (by
        rw [← le_sub_iff_add_le]
        exact abs_le.mpr (by constructor <;> linarith only [hr, ht]))
      hb
  apply
    wide_zero_of_dot_6000 (by linarith only [hr]) (by linarith only [hu]) (by linarith only)
      (by linarith only)
  have h₃ :=
    dot_coordinate ((Complex.abs_re_le_norm _).trans h₁) ((Complex.abs_re_le_norm _).trans h₂)
  have h₄ :=
    dot_coordinate ((Complex.abs_im_le_norm _).trans h₁) ((Complex.abs_im_le_norm _).trans h₂)
  unfold boxDot at hd
  have he := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true hd)
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_abs, Rat.cast_zero, Rat.cast_ofNat] at he h₃ h₄
  simp only [Analysis.rationalComplexCast] at h₃ h₄
  dsimp only
  linarith only [h₃, h₄, he]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
