/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRatioRow

/-! # Explicit constants in the frequency row bound -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At the balanced cell width 3Mw = W, the increasing weight
costs at most 1.35U by squaring and using W³F = U²M. -/
private theorem row_increasing {U M F W w : ℝ} (hu : 0 < U) (hm : 0 < M) (hf : 0 < F) (hw : 0 ≤ w)
    (he : 3 * M * w = W) (hb : W ^ 3 * F = U ^ 2 * M) :
    7 * Real.sqrt F * (M * w * Real.sqrt w) ≤ 1.35 * U := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num only) hu.le)
  rw [mul_pow, mul_pow, mul_pow (M * w), Real.sq_sqrt hf.le, Real.sq_sqrt hw]
  rw [← he] at hb
  apply (mul_le_mul_iff_left₀ hm).mp
  linarith only [hb, mul_pos (sq_pos_of_pos hu) hm]

/-- The reciprocal weight costs at most 8.17W². After clearing
the positive square root and squaring, use the same balance law. -/
private theorem row_decreasing {U M F W w : ℝ} (hf : 0 < F) (hw : 0 ≤ w) (he : 3 * M * w = W)
    (hb : W ^ 3 * F = U ^ 2 * M) :
    5 * U / Real.sqrt F * (2 * M * Real.sqrt (2 * w)) ≤ 8.17 * W ^ 2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos_of_pos hf)]
  apply
    le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg W)) (Real.sqrt_nonneg _))
  rw [mul_pow, mul_pow (2 * M), mul_pow (8.17 * W ^ 2), Real.sq_sqrt (mul_nonneg zero_le_two hw),
    Real.sq_sqrt hf.le]
  have h := congrArg (fun t : ℝ ↦ t * W) hb
  rw [← he] at h ⊢
  linarith only [h, mul_nonneg (mul_nonneg (sq_nonneg U) (sq_nonneg M)) hw]

/-- In one fixed-gcd cell, the diagonal costs at most U and each
other entry obeys the reciprocal phase estimate. Summing the row
gives 2.35U + 8.17W² for the quadratic form bound. -/
theorem sieve_cell_row {t : Finset (ℕ × ℕ)} {D V U F W a b w : ℝ} {l : ℕ} (hd : 0 < D) (hv : 0 < V)
    (hl : 0 < l) (hp : ∀ p ∈ t, RatioPair D V l p) (hc : ∀ p ∈ t, sieveRatio D V p ∈ Set.Icc a b)
    (hw : b - a ≤ w) (hu : 0 < U) (hf : 0 < F) (he : 3 * (D * V / (l : ℝ) ^ 2) * w = W)
    (hb : W ^ 3 * F = U ^ 2 * (D * V / (l : ℝ) ^ 2)) {q : ℕ × ℕ} (hq : q ∈ t) (K : ℕ × ℕ → ℝ)
    (hdiag : K q ≤ U)
    (hoff :
      ∀ p ∈ t,
        p ≠ q →
          let d := |sieveRatio D V p - sieveRatio D V q|
          K p ≤ 7 * Real.sqrt (F * d) + 5 * U / Real.sqrt (F * d)) :
    (∑ p ∈ t, K p) ≤ 2.35 * U + 8.17 * W ^ 2 := by
  let M := D * V / (l : ℝ) ^ 2
  let d := fun p ↦ |sieveRatio D V p - sieveRatio D V q|
  have hm : 0 < M := div_pos (mul_pos hd hv) (pow_pos (Nat.cast_pos.mpr hl) _)
  have hw' := (sub_nonneg.mpr ((hc q hq).1.trans (hc q hq).2)).trans hw
  obtain ⟨hs, ht⟩ := sieve_ratio_row hd hv hl hp hc hw hq
  have hr :=
    (mul_le_mul_of_nonneg_left hs
          (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 7) (Real.sqrt_nonneg F))).trans
      (row_increasing hu hm hf hw' he hb)
  have hk :=
    (mul_le_mul_of_nonneg_left ht
          (div_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 5) hu.le)
            (Real.sqrt_nonneg F))).trans
      (row_decreasing hf hw' he hb)
  rw [← Finset.sum_erase_add t K hq]
  refine
    le_trans
      (add_le_add
        (Finset.sum_le_sum (s := t.erase q) (g := fun p ↦
          7 * Real.sqrt F * Real.sqrt (d p) + 5 * U / Real.sqrt F * (1 / Real.sqrt (d p))) ?_)
        hdiag)
      ?_
  · intro p h
    obtain ⟨hn, hi⟩ := Finset.mem_erase.mp h
    apply (hoff p hi hn).trans
    change 7 * Real.sqrt (F * d p) + 5 * U / Real.sqrt (F * d p) ≤ _
    rw [Real.sqrt_mul hf.le, ← mul_assoc, div_mul_div_comm, mul_one]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    apply (add_le_add_left (add_le_add hr hk) U).trans
    linarith only

/-- After Cauchy–Schwarz across at most 11M/(2W) cells, the row
bound fits the square of the desired factor from (E3). -/
theorem sieve_cell_factor {U M W C : ℝ} (hu : 0 < U) (hm : 0 < M) (hw : 0 < W)
    (hc : C ≤ 11 * M / (2 * W)) :
    C * (2.35 * U + 8.17 * W ^ 2) ≤ (Real.sqrt (M / W) * (3.61 * Real.sqrt U + 6.8 * W)) ^ 2 := by
  have ha :=
    add_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2.35) hu.le)
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 8.17) (sq_nonneg W))
  apply (mul_le_mul_of_nonneg_right hc ha).trans
  rw [mul_pow, Real.sq_sqrt (div_pos hm hw).le,
    show 11 * M / (2 * W) = M / W * (11 / 2) by
      rw [div_mul_div_comm]; ring,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_pos hm hw).le
  linarith only [Real.sq_sqrt hu.le, hu, sq_nonneg W, mul_nonneg (Real.sqrt_nonneg U) hw.le]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
