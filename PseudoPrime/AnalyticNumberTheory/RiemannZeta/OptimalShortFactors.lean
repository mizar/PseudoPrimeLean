/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortBudget
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortBudget

/-! # Error propagation for products of prime powers on the critical line -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At a positive integer on the critical line the power has modulus
the reciprocal square root. This gives uniform bounds for products. -/
private theorem short_norm {s : ℂ} (hs : s.re = 1 / 2) {n : ℕ} (hn : 0 < n) :
    ‖(n : ℂ) ^ (-s)‖ = (Real.sqrt n)⁻¹ := by
  rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re, hs, Real.rpow_neg (Nat.cast_nonneg n),
    Real.sqrt_eq_rpow]

/-- Every positive base gives modulus at most one. -/
theorem short_norm_le {s : ℂ} (hs : s.re = 1 / 2) {n : ℕ} (hn : 0 < n) : ‖(n : ℂ) ^ (-s)‖ ≤ 1 := by
  rw [short_norm hs hn]
  apply inv_le_one_of_one_le₀
  rw [Real.le_sqrt (by norm_num only) (Nat.cast_nonneg n), one_pow]
  exact_mod_cast hn

/-- Bases at least two give strict contraction, uniformly in the height. -/
private theorem short_contract {s : ℂ} (hs : s.re = 1 / 2) {n : ℕ} (hn : 2 ≤ n) :
    ‖(n : ℂ) ^ (-s)‖ ≤ 3 / 4 := by
  rw [short_norm hs (lt_of_lt_of_le (by decide : 0 < 2) hn)]
  have h : (4 : ℝ) / 3 ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num only) (Nat.cast_nonneg n)]
    exact le_trans (by norm_num only : ((4 : ℝ) / 3) ^ 2 ≤ 2) (by exact_mod_cast hn)
  rw [← one_div]
  exact
    (one_div_le_one_div_of_le (by norm_num only) h).trans_eq
      (by norm_num only : 1 / ((4 : ℝ) / 3) = 3 / 4)

/-- For a factor of modulus at most three quarters, eight units of
input error and a final rounding preserve the sixty-unit budget. -/
private theorem short_mul_step {a b x y w : ℂ} (ha : ‖a‖ ≤ 3 / 4) (hb : ‖b‖ ≤ 1)
    (hx : ‖x - a‖ ≤ 8 / 2 ^ 48) (hy : ‖y - b‖ ≤ 60 / 2 ^ 48) (hw : ‖w - x * y‖ ≤ 1 / 2 ^ 48) :
    ‖w - a * b‖ ≤ 60 / 2 ^ 48 := by
  have hu : ‖x‖ ≤ 4 / 5 := by
    have h := norm_sub_norm_le x a
    linarith only [ha, hx, h]
  refine (norm_sub_le_norm_sub_add_norm_sub w (x * y) (a * b)).trans ?_
  rw [show x * y - a * b = x * (y - b) + (x - a) * b by ring]
  refine (add_le_add hw (norm_add_le _ _)).trans ?_
  rw [norm_mul, norm_mul]
  have h₁ := mul_le_mul hu hy (norm_nonneg _) (by norm_num only : (0 : ℝ) ≤ 4 / 5)
  have h₂ := mul_le_mul hx hb (norm_nonneg _) (by norm_num only : (0 : ℝ) ≤ 8 / 2 ^ 48)
  linarith only [h₁, h₂]

/-- Each entry is an accurate seed or a rounded product of a seed at
least two and an earlier entry. No primality proof is required. -/
def ShortFactors (s : ℂ) (N : ℕ) (v : ℕ → ℂ) : Prop :=
  ∀ n,
    0 < n →
      n ≤ N →
      ‖v n - (n : ℂ) ^ (-s)‖ ≤ 8 / 2 ^ 48 ∨
        ∃ p m : ℕ,
          2 ≤ p ∧
            0 < m ∧ n = p * m ∧ ‖v p - (p : ℂ) ^ (-s)‖ ≤ 8 / 2 ^ 48 ∧ ‖v n - v p * v m‖ ≤ 1 / 2 ^ 48

/-- Induction over the base propagates seed precision through an arbitrary
factorization. Contraction avoids accumulating error with the depth. -/
theorem short_factor_error {s : ℂ} (hs : s.re = 1 / 2) {N : ℕ} {v : ℕ → ℂ} (hv : ShortFactors s N v)
    (n : ℕ) (hn : 0 < n) (hu : n ≤ N) : ‖v n - (n : ℂ) ^ (-s)‖ ≤ 60 / 2 ^ 48 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases hv n hn hu with h | ⟨p, m, hp, hm, rfl, hx, hw⟩
    · exact h.trans (by norm_num only)
    have lt : m < p * m := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < p from hp) hm
    rw [Nat.cast_mul, Complex.natCast_mul_cpow]
    exact
      short_mul_step (short_contract hs hp) (short_norm_le hs hm) hx (ih m lt hm (lt.le.trans hu))
        hw

/-- The seed and product checks, coefficient precision and exact sum
suffice for the endpoint certificate used by the zero theorem. -/
theorem short_terms_of_factors {N : ℕ} (hn : 0 < N) {t : ℝ} {p : ℚ × ℚ} {v : ℕ → ℂ} {d w s : ℂ}
    (hs : s = ↑(1 / 2 : ℝ) + ↑t * Complex.I) (hv : ShortFactors s N v)
    (hc : ‖emCoefficient s N 32‖ ≤ 160) (hd : ‖d - emCoefficient s N 32‖ ≤ 6200 / 2 ^ 48)
    (hw : ‖w - d * v N‖ ≤ 1 / 2 ^ 48)
    (hp : Analysis.rationalComplexCast p = (∑ j ∈ Finset.Icc 1 (N - 1), v j) + w) :
    ShortTerms N t p := by
  have hr : s.re = 1 / 2 := by
    rw [hs]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero]
  have he := short_factor_error hr hv
  unfold ShortTerms
  rw [← hs]
  refine ⟨v, w, ?_, short_product_error hc (short_norm_le hr hn) hd (he N hn le_rfl) hw, hp⟩
  intro j hj
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
  exact he j hl (hu.trans (Nat.sub_le _ _))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
