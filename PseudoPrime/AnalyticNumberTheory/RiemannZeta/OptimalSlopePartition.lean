/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRatioPhase

/-! # Derivative bands for the reciprocal sum -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The floor of slope plus ρ ranges over at most 3T + 2 integers
when all slopes are between T and 4T. -/
private theorem slope_band_count {T ρ : ℝ} (ht : 0 ≤ T) (hr : 0 < ρ) :
    ((Finset.Icc ⌊T + ρ⌋₊ ⌊4 * T + ρ⌋₊).card : ℝ) ≤ 3 * T + 2 := by
  have h : T + ρ ≤ 4 * T + ρ := by linarith only [ht]
  rw [Nat.card_Icc, Nat.cast_sub ((Nat.floor_mono h).trans (Nat.le_succ _)), Nat.cast_succ]
  linarith only [Nat.floor_le ((add_nonneg ht hr.le).trans h), Nat.lt_floor_add_one (T + ρ)]

/-- In a band of slopes of width 2ρ, a decline of at least 2ρ²
per step bounds the number of integer indices by 1/ρ + 1. -/
private theorem slope_close_count (t : Finset ℕ) (d : ℕ → ℝ) {ρ y : ℝ} (hr : 0 < ρ)
    (hd : ∀ m ∈ t, d m ∈ Set.Icc (y - ρ) (y + ρ))
    (hg : ∀ m ∈ t, ∀ n ∈ t, m ≤ n → 2 * ρ ^ 2 * (n - (m : ℝ)) ≤ d m - d n) :
    (t.card : ℝ) ≤ 1 / ρ + 1 := by
  by_cases ht : t.Nonempty
  · have hc :=
      Finset.card_le_card
        (show t ⊆ Finset.Icc (t.min' ht) (t.max' ht) from fun m h ↦
          Finset.mem_Icc.mpr ⟨t.min'_le m h, t.le_max' m h⟩)
    have ha := t.min'_mem ht
    have hb := t.max'_mem ht
    have he := t.min'_le _ hb
    rw [Nat.card_Icc] at hc
    apply (Nat.cast_le.mpr hc).trans
    rw [Nat.cast_sub (he.trans (Nat.le_succ _)), Nat.cast_succ]
    have h : (t.max' ht : ℝ) - t.min' ht ≤ 1 / ρ := by
      rw [le_div_iff₀ hr]
      apply (mul_le_mul_iff_left₀ hr).mp
      linarith only [hg _ ha _ hb he, (hd _ ha).2, (hd _ hb).1]
    linarith only [h]
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.card_empty, Nat.cast_zero]
    exact add_nonneg (one_div_pos.mpr hr).le zero_le_one

/-- A finite sum of unit complex phases costs at most the number
of its terms. Use this both near integers and at large curvature. -/
theorem unit_phase_count (s : Finset ℕ) (f : ℕ → ℂ) (hf : ∀ m ∈ s, ‖f m‖ = 1) :
    ‖∑ m ∈ s, f m‖ ≤ (s.card : ℝ) := by
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- A single slope band splits at k + ρ. The close part is short,
and the remaining part is estimated by the first difference bound. -/
private theorem slope_band_sum (t : Finset ℕ) (f : ℕ → ℂ) (d : ℕ → ℝ) {ρ : ℝ} (hr : 0 < ρ)
    (hf : ∀ m ∈ t, ‖f m‖ = 1) (hg : ∀ m ∈ t, ∀ n ∈ t, m ≤ n → 2 * ρ ^ 2 * (n - (m : ℝ)) ≤ d m - d n)
    (k : ℕ) (hk : ∀ m ∈ t, d m ∈ Set.Ico (k - ρ) (k + 1 - ρ))
    (hfar : ‖∑ m ∈ t with ¬d m ≤ k + ρ, f m‖ ≤ 1 / ρ) : ‖∑ m ∈ t, f m‖ ≤ 2 / ρ + 1 := by
  let r := t.filter fun m ↦ d m ≤ k + ρ
  have hi : ∀ m ∈ r, m ∈ t := fun m h ↦ (Finset.mem_filter.mp h).1
  have hc :=
    slope_close_count r d (y := k) hr (fun m h ↦ ⟨(hk m (hi m h)).1, (Finset.mem_filter.mp h).2⟩)
      (fun m h n h' ↦ hg m (hi m h) n (hi n h'))
  have hs := (unit_phase_count r f (fun m h ↦ hf m (hi m h))).trans hc
  rw [← Finset.sum_filter_add_sum_filter_not t (fun m ↦ d m ≤ k + ρ)]
  apply ((norm_add_le _ _).trans (add_le_add hs hfar)).trans
  exact le_of_eq (by ring)

/-- Partition a decreasing slope by the integer part of d + ρ.
Only the subintervals at distance at least ρ from integers require
cancellation. All other contributions are bounded by counting. -/
theorem slope_partition (s : Finset ℕ) (f : ℕ → ℂ) (d : ℕ → ℝ) {T ρ : ℝ} (ht : 0 ≤ T) (hr : 0 < ρ)
    (hf : ∀ m ∈ s, ‖f m‖ = 1) (hd : ∀ m ∈ s, d m ∈ Set.Icc T (4 * T))
    (hg : ∀ m ∈ s, ∀ n ∈ s, m ≤ n → 2 * ρ ^ 2 * (n - (m : ℝ)) ≤ d m - d n)
    (hfar : ∀ k : ℕ, ‖∑ m ∈ s with d m ∈ Set.Ioo (k + ρ) (k + 1 - ρ), f m‖ ≤ 1 / ρ) :
    ‖∑ m ∈ s, f m‖ ≤ (3 * T + 2) * (2 / ρ + 1) := by
  let c := Finset.Icc ⌊T + ρ⌋₊ ⌊4 * T + ρ⌋₊
  let g := fun m ↦ ⌊d m + ρ⌋₊
  have hi : ∀ m ∈ s, g m ∈ c := fun m h ↦
    Finset.mem_Icc.mpr
      ⟨Nat.floor_mono (add_le_add_left (hd m h).1 ρ), Nat.floor_mono (add_le_add_left (hd m h).2 ρ)⟩
  have he (m : ℕ) (h : m ∈ s) (k : ℕ) : g m = k ↔ d m ∈ Set.Ico (k - ρ) (k + 1 - ρ) := by
    unfold g
    rw [Nat.floor_eq_iff (add_nonneg (ht.trans (hd m h).1) hr.le), Set.mem_Ico]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨by linarith only [ha], by linarith only [hb]⟩
    · rintro ⟨ha, hb⟩
      exact ⟨by linarith only [ha], by linarith only [hb]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hi f]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ (2 / ρ + 1) ?_).trans ?_
  · intro k _
    refine
      slope_band_sum _ f d hr (fun m h ↦ hf m (Finset.mem_filter.mp h).1)
        (fun m h n h' ↦ hg m (Finset.mem_filter.mp h).1 n (Finset.mem_filter.mp h').1) k
        (fun m h ↦ (he m (Finset.mem_filter.mp h).1 k).mp (Finset.mem_filter.mp h).2) ?_
    rw [Finset.filter_filter]
    have heq :
      (s.filter fun m ↦ g m = k ∧ ¬d m ≤ k + ρ) =
        s.filter fun m ↦ d m ∈ Set.Ioo (k + ρ) (k + 1 - ρ) := by
      apply Finset.filter_congr
      intro m h
      rw [he m h, Set.mem_Ioo, Set.mem_Ico, not_le]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by linarith only [h.1, hr], h.2⟩, h.1⟩⟩
    rw [heq]
    exact hfar k
  · rw [nsmul_eq_mul]
    exact
      mul_le_mul_of_nonneg_right (slope_band_count ht hr)
        (add_nonneg (div_pos two_pos hr).le zero_le_one)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
