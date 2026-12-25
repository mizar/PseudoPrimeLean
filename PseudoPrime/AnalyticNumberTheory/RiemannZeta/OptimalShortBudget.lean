/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortBox
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortBox
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGrouped64

/-! # Fixed-point error budget for grouped endpoint sums -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Each ordinary term is allowed sixty units in the last place.
Summing at most 1600 such terms leaves ample room for the endpoint. -/
private theorem short_sum_error {s : ℂ} {N : ℕ} (hm : N ≤ 1600) (v : ℕ → ℂ)
    (hv : ∀ j ∈ Finset.Icc 1 (N - 1), ‖v j - (j : ℂ) ^ (-s)‖ ≤ 60 / 2 ^ 48) :
    ‖(∑ j ∈ Finset.Icc 1 (N - 1), v j) - ∑ j ∈ Finset.Icc 1 (N - 1), (j : ℂ) ^ (-s)‖ ≤
      96000 / 2 ^ 48 := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hv).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel_right]
  have h : ((N - 1 : ℕ) : ℝ) ≤ 1600 := by exact_mod_cast (Nat.sub_le N 1).trans hm
  linarith only [h]

/-- A rounded endpoint product costs at most 16000 units if the coefficient
is accurate to 6200 units and the endpoint power to sixty units. -/
theorem short_product_error {c d x y w : ℂ} (hc : ‖c‖ ≤ 160) (hx : ‖x‖ ≤ 1)
    (hd : ‖d - c‖ ≤ 6200 / 2 ^ 48) (hy : ‖y - x‖ ≤ 60 / 2 ^ 48) (hw : ‖w - d * y‖ ≤ 1 / 2 ^ 48) :
    ‖w - c * x‖ ≤ 16000 / 2 ^ 48 := by
  have hu : ‖d‖ ≤ 161 := by
    have h := norm_sub_norm_le d c
    linarith only [hc, hd, h]
  refine (norm_sub_le_norm_sub_add_norm_sub w (d * y) (c * x)).trans ?_
  rw [show d * y - c * x = d * (y - x) + (d - c) * x by ring]
  refine (add_le_add hw (norm_add_le _ _)).trans ?_
  rw [norm_mul, norm_mul]
  have ha := mul_le_mul hu hy (norm_nonneg _) (by norm_num only : (0 : ℝ) ≤ 161)
  have hb := mul_le_mul hd hx (norm_nonneg _) (by norm_num only : (0 : ℝ) ≤ 6200 / 2 ^ 48)
  linarith only [ha, hb]

/-- For a cutoff at most 1600 the termwise and endpoint budgets
imply the finite error accepted by the rational dot test. -/
theorem short_finite_error {N : ℕ} (hm : N ≤ 1600) {t : ℝ} {p : ℚ × ℚ} (v : ℕ → ℂ) (w : ℂ) (s : ℂ)
    (hs : s = ↑(1 / 2 : ℝ) + ↑t * Complex.I)
    (hv : ∀ j ∈ Finset.Icc 1 (N - 1), ‖v j - (j : ℂ) ^ (-s)‖ ≤ 60 / 2 ^ 48)
    (hw : ‖w - emCoefficient s N 32 * (N : ℂ) ^ (-s)‖ ≤ 16000 / 2 ^ 48)
    (hp : Analysis.rationalComplexCast p = (∑ j ∈ Finset.Icc 1 (N - 1), v j) + w) :
    ‖shortFinite N t - Analysis.rationalComplexCast p‖ ≤ ((18 / 10 ^ 9 : ℚ) : ℝ) := by
  rw [norm_sub_rev, hp, shortFinite, ← hs, emGrouped64, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add (short_sum_error hm v hv) hw).trans ?_)
  norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]

/-- Termwise certificate for one endpoint. The finite values v and the
rounded correction w must sum exactly to the rational center p. -/
def ShortTerms (N : ℕ) (t : ℝ) (p : ℚ × ℚ) : Prop :=
  let s := (↑(1 / 2 : ℝ) + ↑t * Complex.I : ℂ)
  ∃ (v : ℕ → ℂ) (w : ℂ),
    (∀ j ∈ Finset.Icc 1 (N - 1), ‖v j - (j : ℂ) ^ (-s)‖ ≤ 60 / 2 ^ 48) ∧
      ‖w - emCoefficient s N 32 * (N : ℂ) ^ (-s)‖ ≤ 16000 / 2 ^ 48 ∧
      Analysis.rationalComplexCast p = (∑ j ∈ Finset.Icc 1 (N - 1), v j) + w

/-- Two termwise certificates and an exact rational comparison suffice
for a zero within one millionth of the center. -/
theorem zero_of_short_terms {r : ℚ} {N : ℕ} {p q : ℚ × ℚ} (hn : 128 ≤ N) (hm : N ≤ 1600)
    (hr : 14 ≤ (r : ℝ)) (hu : (r : ℝ) ≤ 5999) (ht : (r : ℝ) + 65 ≤ 4 * (N : ℝ))
    (ha : ShortTerms N (r - 1 / 1000000) p) (hb : ShortTerms N (r + 1 / 1000000) q)
    (hd : boxDot p q (1 / 10 ^ 11 + 18 / 10 ^ 9) = true) :
    ∃ t ∈ Set.Ioo ((r : ℝ) - 1 / 1000000) ((r : ℝ) + 1 / 1000000),
      riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I) = 0 := by
  obtain ⟨v, w, hv, hw, hp⟩ := ha
  obtain ⟨x, y, hx, hy, hq⟩ := hb
  exact
    zero_of_short_box hn hm hr hu ht (short_finite_error hm v w _ rfl hv hw hp)
      (short_finite_error hm x y _ rfl hx hy hq) hd

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
