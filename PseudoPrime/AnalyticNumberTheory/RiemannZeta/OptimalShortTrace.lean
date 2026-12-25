/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaUnit64
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortFactors
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaUnit64
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGrouped64

/-! # Fixed-point roundoff for the 32 normalized corrections -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A rounded multiplication by a unit-disk factor adds at most three
units of absolute error when the previous approximation has norm at most two. -/
private theorem unit_round {a b x y w : ℂ} (hx : ‖x‖ ≤ 2) (hb : ‖b‖ ≤ 1) (hy : ‖y - b‖ ≤ 1 / 2 ^ 48)
    (hw : ‖w - x * y‖ ≤ 1 / 2 ^ 48) : ‖w - a * b‖ ≤ ‖x - a‖ + 3 / 2 ^ 48 := by
  refine (norm_sub_le_norm_sub_add_norm_sub w (x * y) (a * b)).trans ?_
  rw [show x * y - a * b = x * (y - b) + (x - a) * b by ring]
  refine (add_le_add hw (norm_add_le _ _)).trans ?_
  rw [norm_mul, norm_mul]
  have h₁ := mul_le_mul hx hy (norm_nonneg _) (by norm_num only : (0 : ℝ) ≤ 2)
  have h₂ := mul_le_of_le_one_right (norm_nonneg (x - a)) hb
  linarith only [h₁, h₂]

/-- A numerical coefficient trace starts at one, rounds each of the 63
ratios and products, and rounds the 32 weighted terms and the pole.
The value d must be their exact sum. -/
structure ShortCorrections (s : ℂ) (N : ℕ) (v u : ℕ → ℂ) (z d : ℂ) : Prop where
  /-- Empty product. -/
  start : v 0 = 1
  /-- One rounding of the ratio and one of the complex product. -/
  step :
    ∀ (k : ℕ),
      k < 63 →
        ∃ y : ℂ, ‖y - (s + k) / (4 * (N : ℂ))‖ ≤ 1 / 2 ^ 48 ∧ ‖v (k + 1) - v k * y‖ ≤ 1 / 2 ^ 48
  /-- Each weighted correction uses a rounded rational coefficient. -/
  weight :
    ∀ j < 32,
      ∃ y : ℂ, ‖y - (emScaledBern j : ℂ)‖ ≤ 1 / 2 ^ 48 ∧ ‖u j - v (2 * j + 1) * y‖ ≤ 1 / 2 ^ 48
  /-- The pole and half endpoint are rounded together. -/
  pole : ‖z - (1 / 2 + (N : ℂ) / (s - 1))‖ ≤ 1 / 2 ^ 48
  /-- No rounding is needed to add fixed-point values. -/
  total : d = z + ∑ j ∈ Finset.range 32, u j

variable {s : ℂ} {N : ℕ} {v u : ℕ → ℂ} {z d : ℂ}

/-- The running error costs at most three units per factor. -/
private theorem unit_trace_error (hs : s.re = 1 / 2) (hn : 0 < N) (ht : |s.im| + 64 ≤ 4 * (N : ℝ))
    (h : ShortCorrections s N v u z d) {k : ℕ} (hk : k ≤ 63) :
    ‖v k - emUnit s N k‖ ≤ 3 * k / 2 ^ 48 := by
  induction k with
  | zero =>
    simp only [h.start, emUnit, emRatio, Finset.range_zero, Finset.prod_empty, pow_zero, div_one,
      sub_self, norm_zero, Nat.cast_zero, mul_zero, zero_div, le_refl]
  | succ k ih =>
    obtain ⟨y, hy, hw⟩ := h.step k hk
    have e := ih (Nat.le_of_succ_le hk)
    have hl : (k : ℝ) ≤ 63 := by exact_mod_cast Nat.le_of_succ_le hk
    have hj : k < 64 := Nat.lt_of_lt_of_le hk (by decide)
    have hx : ‖v k‖ ≤ 2 := by
      linarith only [norm_sub_norm_le (v k) (emUnit s N k), em_unit_le hs hn ht hj.le, e, hl]
    rw [em_unit_succ, Nat.cast_succ]
    exact
      (unit_round (a := emUnit s N k) hx (em_unit_factor hs hn ht hj) hy hw).trans
        (by linarith only [e])

/-- Multiplying each odd product by its rounded weight costs at most
192 units including the 63 preceding steps. -/
private theorem unit_term_error (hs : s.re = 1 / 2) (hn : 0 < N) (ht : |s.im| + 64 ≤ 4 * (N : ℝ))
    (h : ShortCorrections s N v u z d) {j : ℕ} (hj : j < 32) :
    ‖u j - (emScaledBern j : ℂ) * emUnit s N (2 * j + 1)‖ ≤ 192 / 2 ^ 48 := by
  obtain ⟨y, hy, hw⟩ := h.weight j hj
  have hk : 2 * j + 1 ≤ 63 := by linarith only [hj]
  have hl : ((2 * j + 1 : ℕ) : ℝ) ≤ 63 := by exact_mod_cast hk
  have e := unit_trace_error hs hn ht h hk
  have hx : ‖v (2 * j + 1)‖ ≤ 2 := by
    have hu := em_unit_le hs hn ht (hk.trans (by decide : 63 ≤ 64))
    linarith only [norm_sub_norm_le (v (2 * j + 1)) (emUnit s N (2 * j + 1)), hu, e, hl]
  rw [mul_comm (emScaledBern j : ℂ)]
  refine (unit_round hx (em_scaled_bern_le j) hy hw).trans ?_
  linarith only [e, hl]

/-- The 32 terms plus the pole fit the 6200-unit coefficient budget. -/
theorem short_correction_error (hs : s.re = 1 / 2) (hn : 0 < N) (ht : |s.im| + 64 ≤ 4 * (N : ℝ))
    (h : ShortCorrections s N v u z d) : ‖d - emCoefficient s N 32‖ ≤ 6200 / 2 ^ 48 := by
  rw [h.total, em_scaled_eq, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans ((add_le_add h.pole (norm_sum_le _ _)).trans ?_)
  refine
    (add_le_add le_rfl
          (Finset.sum_le_sum fun j hj => unit_term_error hs hn ht h (Finset.mem_range.mp hj))).trans
      ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  norm_num only

/-- A trace checks only seed values, local multiplications, the pole
and the exact sum. The global error is derived from these local checks. -/
def ShortTrace (N : ℕ) (t : ℝ) (p : ℚ × ℚ) : Prop :=
  let a := (↑(1 / 2 : ℝ) + ↑t * Complex.I : ℂ)
  ∃ (f v u : ℕ → ℂ) (z d w : ℂ),
    ShortFactors a N f ∧
      ShortCorrections a N v u z d ∧
      ‖w - d * f N‖ ≤ 1 / 2 ^ 48 ∧
      Analysis.rationalComplexCast p = (∑ j ∈ Finset.Icc 1 (N - 1), f j) + w

/-- The uniform coefficient bound and the two propagation estimates
turn a local trace into the termwise certificate at either endpoint. -/
theorem short_trace_terms (hn : 0 < N) (hm : N ≤ 1600) {t : ℝ} (hl : 13 ≤ |t|)
    (ht : |t| + 64 ≤ 4 * (N : ℝ)) {p : ℚ × ℚ} (h : ShortTrace N t p) : ShortTerms N t p := by
  let a := (↑(1 / 2 : ℝ) + ↑t * Complex.I : ℂ)
  have hr : a.re = 1 / 2 := by
    simp only [a, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hi : a.im = t := by
    simp only [a, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
  rw [← hi] at hl ht
  obtain ⟨f, b, c, x, y, w, hf, hc, hw, hp⟩ := h
  exact
    short_terms_of_factors hn rfl hf (em_coefficient_le hr hn hm hl ht)
      (short_correction_error hr hn ht hc) hw hp

/-- Local arithmetic checks at both endpoints and the rational dot
test enclose a critical-line zero in the open interval. -/
theorem zero_of_short_traces {r : ℚ} {p q : ℚ × ℚ} (hn : 128 ≤ N) (hm : N ≤ 1600)
    (hr : 14 ≤ (r : ℝ)) (hu : (r : ℝ) ≤ 5999) (ht : (r : ℝ) + 65 ≤ 4 * (N : ℝ))
    (ha : ShortTrace N (r - 1 / 1000000) p) (hb : ShortTrace N (r + 1 / 1000000) q)
    (hd : boxDot p q (1 / 10 ^ 11 + 18 / 10 ^ 9) = true) :
    ∃ t ∈ Set.Ioo ((r : ℝ) - 1 / 1000000) ((r : ℝ) + 1 / 1000000),
      riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I) = 0 := by
  have h : 0 < N := lt_of_lt_of_le (by decide : 0 < 128) hn
  have hl : 0 ≤ (r : ℝ) - 1 / 1000000 := by linarith only [hr]
  have hg : 0 ≤ (r : ℝ) + 1 / 1000000 := by linarith only [hr]
  apply zero_of_short_terms hn hm hr hu ht _ _ hd
  · apply short_trace_terms h hm _ _ ha <;> rw [abs_of_nonneg hl] <;> linarith only [hr, ht]
  · apply short_trace_terms h hm _ _ hb <;> rw [abs_of_nonneg hg] <;> linarith only [hr, ht]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
