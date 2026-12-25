/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRatioGap

/-! # One-sided sums over separated frequencies -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Removing a maximal distance d leaves a gap of 1/M. The
decrement in 2M√d pays for the reciprocal square root at d. -/
private theorem gap_sqrt_step {M d : ℝ} (hm : 0 < M) (hd : 1 / M ≤ d) :
    2 * M * Real.sqrt (d - 1 / M) + 1 / Real.sqrt d ≤ 2 * M * Real.sqrt d := by
  have hp := (one_div_pos.mpr hm).trans_le hd
  have he : 1 / M ≤ 2 * Real.sqrt d * (Real.sqrt d - Real.sqrt (d - 1 / M)) := by
    linarith only [Real.sq_sqrt hp.le, Real.sq_sqrt (sub_nonneg.mpr hd),
      sq_nonneg (Real.sqrt d - Real.sqrt (d - 1 / M))]
  rw [div_le_iff₀ hm] at he
  rw [← le_sub_iff_add_le', div_le_iff₀ (Real.sqrt_pos_of_pos hp)]
  linarith only [he]

/-- A finite set of distances in [1/M,b] with gaps at least 1/M
has size at most Mb and reciprocal square root sum at most 2M√b.
Erase a farthest point and decrease the upper endpoint. -/
theorem gap_one_side {ι : Type} (t : Finset ι) (d : ι → ℝ) {M b : ℝ} (hm : 0 < M) (hb : 0 ≤ b)
    (hd : ∀ i ∈ t, d i ∈ Set.Icc (1 / M) b) (hg : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → 1 / M ≤ |d i - d j|) :
    (t.card : ℝ) ≤ M * b ∧ (∑ i ∈ t, 1 / Real.sqrt (d i)) ≤ 2 * M * Real.sqrt b := by
  classical
    induction t using Finset.strongInductionOn generalizing b with
  | _ t ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨i, hi, hx⟩ := Finset.exists_max_image t d ht
      obtain ⟨ha, hu⟩ := hd i hi
      have hr : ∀ j ∈ t.erase i, d j ∈ Set.Icc (1 / M) (d i - 1 / M) := by
        intro j hj
        obtain ⟨hn, hj'⟩ := Finset.mem_erase.mp hj
        have he := hg i hi j hj' hn.symm
        rw [abs_of_nonneg (sub_nonneg.mpr (hx j hj'))] at he
        exact ⟨(hd j hj').1, by linarith only [he]⟩
      obtain ⟨hc, hs⟩ :=
        ih _ (Finset.erase_ssubset hi) (sub_nonneg.mpr ha) hr
          (fun j hj k hk ↦ hg j (Finset.mem_erase.mp hj).2 k (Finset.mem_erase.mp hk).2)
      constructor
      · rw [← Finset.card_erase_add_one hi, Nat.cast_add, Nat.cast_one]
        rw [mul_sub, mul_one_div_cancel hm.ne'] at hc
        linarith only [hc, mul_le_mul_of_nonneg_left hu hm.le]
      · rw [← Finset.sum_erase_add t (fun j ↦ 1 / Real.sqrt (d j)) hi]
        exact
          ((add_le_add_left hs _).trans (gap_sqrt_step hm ha)).trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (mul_nonneg zero_le_two hm.le))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.card_empty, Nat.cast_zero,
        Finset.sum_empty]
      exact ⟨mul_nonneg hm.le hb, mul_nonneg (mul_nonneg zero_le_two hm.le) (Real.sqrt_nonneg _)⟩

/-- On either side of zero, absolute differences of distances
coincide with the gaps of the signed displacements. Use the count
for the increasing weight and the telescoping sum for its reciprocal. -/
private theorem gap_side_sums {ι : Type} (t : Finset ι) (u : ι → ℝ) {M b w : ℝ} (hm : 0 < M)
    (hb : 0 ≤ b) (hw : b ≤ w) (hd : ∀ i ∈ t, |u i| ∈ Set.Icc (1 / M) b)
    (hg : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → 1 / M ≤ |u i - u j|)
    (hs : (∀ i ∈ t, 0 ≤ u i) ∨ (∀ i ∈ t, u i ≤ 0)) :
    (∑ i ∈ t, Real.sqrt |u i|) ≤ M * b * Real.sqrt w ∧
      (∑ i ∈ t, 1 / Real.sqrt |u i|) ≤ 2 * M * Real.sqrt b := by
  have he : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → 1 / M ≤ abs (|u i| - |u j|) := by
    intro i hi j hj hn
    rcases hs with hp | hp
    · rw [abs_of_nonneg (hp i hi), abs_of_nonneg (hp j hj)]
      exact hg i hi j hj hn
    · rw [abs_of_nonpos (hp i hi), abs_of_nonpos (hp j hj), neg_sub_neg, abs_sub_comm]
      exact hg i hi j hj hn
  obtain ⟨hc, ht⟩ := gap_one_side t (fun i ↦ |u i|) hm hb hd he
  refine ⟨?_, ht⟩
  have h :=
    Finset.sum_le_card_nsmul t (fun i ↦ Real.sqrt |u i|) (Real.sqrt w)
      (fun i hi ↦ Real.sqrt_le_sqrt ((hd i hi).2.trans hw))
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))

/-- For separated signed offsets avoiding zero, sum the two
off-diagonal weights across a cell of width at most w. The
reciprocal weight uses the actual lengths on each side. -/
theorem gap_cell_sums {ι : Type} (t : Finset ι) (u : ι → ℝ) {M a b w : ℝ} (hm : 0 < M) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hw : a + b ≤ w) (hu : ∀ i ∈ t, u i ∈ Set.Icc (-a) b) (hd : ∀ i ∈ t, 1 / M ≤ |u i|)
    (hg : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → 1 / M ≤ |u i - u j|) :
    (∑ i ∈ t, Real.sqrt |u i|) ≤ M * w * Real.sqrt w ∧
      (∑ i ∈ t, 1 / Real.sqrt |u i|) ≤ 2 * M * Real.sqrt (2 * w) := by
  let p := fun i ↦ 0 ≤ u i
  have hr :=
    gap_side_sums (t.filter p) u hm hb (by linarith only [hw, ha] : b ≤ w)
      (fun i hi ↦ by
        obtain ⟨h, h'⟩ := Finset.mem_filter.mp hi
        exact ⟨hd i h, (abs_of_nonneg h').le.trans (hu i h).2⟩)
      (fun i hi j hj ↦ hg i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
      (Or.inl fun i hi ↦ (Finset.mem_filter.mp hi).2)
  have hl :=
    gap_side_sums (t.filter fun i ↦ ¬p i) u hm ha (by linarith only [hw, hb] : a ≤ w)
      (fun i hi ↦ by
        obtain ⟨h, h'⟩ := Finset.mem_filter.mp hi
        exact ⟨hd i h, (abs_of_nonpos (not_le.mp h').le).le.trans (neg_le.mp (hu i h).1)⟩)
      (fun i hi j hj ↦ hg i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
      (Or.inr fun i hi ↦ (not_le.mp (Finset.mem_filter.mp hi).2).le)
  constructor
  · rw [← Finset.sum_filter_add_sum_filter_not t p]
    apply (add_le_add hr.1 hl.1).trans
    rw [← add_mul, ← mul_add, add_comm b a]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hm.le) (Real.sqrt_nonneg _)
  · rw [← Finset.sum_filter_add_sum_filter_not t p]
    apply (add_le_add hr.2 hl.2).trans
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two hm.le)
    apply Real.le_sqrt_of_sq_le
    linarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, hw, sq_nonneg (Real.sqrt a - Real.sqrt b)]

/-- Apply the cell estimates to the off-diagonal part of a row
of the fixed-gcd frequency matrix, using M = DV/l². -/
theorem sieve_ratio_row {t : Finset (ℕ × ℕ)} {D V a b w : ℝ} {l : ℕ} (hd : 0 < D) (hv : 0 < V)
    (hl : 0 < l) (hp : ∀ p ∈ t, RatioPair D V l p) (hc : ∀ p ∈ t, sieveRatio D V p ∈ Set.Icc a b)
    (hw : b - a ≤ w) {q : ℕ × ℕ} (hq : q ∈ t) :
    let M := D * V / (l : ℝ) ^ 2
    let u := fun p ↦ sieveRatio D V p - sieveRatio D V q
    (∑ p ∈ t.erase q, Real.sqrt |u p|) ≤ M * w * Real.sqrt w ∧
      (∑ p ∈ t.erase q, 1 / Real.sqrt |u p|) ≤ 2 * M * Real.sqrt (2 * w) := by
  intro M u
  obtain ⟨ha, hb⟩ := hc q hq
  have hm : 0 < M := div_pos (mul_pos hd hv) (pow_pos (Nat.cast_pos.mpr hl) _)
  apply gap_cell_sums _ _ hm (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) (by linarith only [hw])
  · intro i hi
    obtain ⟨h₁, h₂⟩ := hc i (Finset.mem_erase.mp hi).2
    unfold u
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  · intro i hi
    obtain ⟨hn, ht⟩ := Finset.mem_erase.mp hi
    exact sieve_ratio_gap hd hv hl (hp i ht) (hp q hq) hn
  · intro i hi j hj hn
    unfold u
    rw [sub_sub_sub_cancel_right]
    exact
      sieve_ratio_gap hd hv hl (hp i (Finset.mem_erase.mp hi).2) (hp j (Finset.mem_erase.mp hj).2)
        hn

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
