/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSlopeSum

/-! # Reciprocal phase sums on integer intervals -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The positive difference A/m - A/(m+1) lies between the
absolute slopes at the two endpoints. This also gives monotonicity
by comparing adjacent differences at the shared endpoint. -/
private theorem reciprocal_step_range {A : ℝ} (ha : 0 < A) {m : ℕ} (hm : (0 : ℝ) < m) :
    A / (m : ℝ) - A / (↑(m + 1) : ℝ) ∈ Set.Icc (A / (↑(m + 1) : ℝ) ^ 2) (A / (m : ℝ) ^ 2) := by
  have hn := add_pos hm zero_lt_one
  have he : (m : ℝ) ≤ m + 1 := le_add_of_nonneg_right zero_le_one
  rw [Nat.cast_succ, div_sub_div _ _ hm.ne' hn.ne', show A * (m + 1 : ℝ) - m * A = A by ring, sq,
    sq]
  exact
    ⟨div_le_div_of_nonneg_left ha.le (mul_pos hm hn) (mul_le_mul_of_nonneg_right he hn.le),
      div_le_div_of_nonneg_left ha.le (mul_pos hm hm) (mul_le_mul_of_nonneg_left he hm.le)⟩

/-- A slope band on a closed integer interval gives the first
difference bound. Subtracting k does not change any unit phase. -/
private theorem reciprocal_band_Icc {a b k : ℕ} {A ρ : ℝ} (ha : 0 < A) (hr : 0 < ρ) (hl : ρ < 1 / 7)
    (hab : a ≤ b) (hp : ∀ m : ℕ, a ≤ m → m ≤ b → (0 : ℝ) < m)
    (hd : ∀ m : ℕ, a ≤ m → m ≤ b → A / (m : ℝ) ^ 2 ∈ Set.Ioo (k + ρ) (k + 1 - ρ)) :
    ‖∑ m ∈ Finset.Icc a b, sievePhase 1 (A / m)‖ ≤ 1 / ρ := by
  let x := fun m : ℕ ↦ A / m - A / (↑(m + 1) : ℝ) - k
  refine
    monotone_phase_sum hr (by linarith only [hl]) hab _ x (fun _ _ _ ↦ sieve_phase_unit _) ?_ ?_
      (fun _ _ _ ↦ sieve_phase_step _ _ k)
  · intro m h h'
    obtain ⟨h₁, h₂⟩ := reciprocal_step_range ha (hp m h h'.le)
    have he := (hd (m + 1) (h.trans (Nat.le_succ _)) h').1.trans_le h₁
    have hu := h₂.trans_lt (hd m h h'.le).2
    unfold x
    exact ⟨by linarith only [he], by linarith only [hu]⟩
  · intro m h h'
    have hm := hp m h ((Nat.le_succ _).trans h'.le)
    have hn := hp (m + 1) (h.trans (Nat.le_succ _)) h'.le
    exact sub_le_sub_right ((reciprocal_step_range ha hn).2.trans (reciprocal_step_range ha hm).1) _

/-- For a positive decreasing absolute slope, the points in a
single open slope band form an integer interval, possibly empty.
Apply the first difference estimate to its extremal indices. -/
private theorem reciprocal_band_sum {s : Finset ℕ} (hs : Set.OrdConnected (s : Set ℕ))
    (hp : ∀ m ∈ s, (0 : ℝ) < m) {A ρ : ℝ} (ha : 0 < A) (hr : 0 < ρ) (hl : ρ < 1 / 7) (k : ℕ) :
    ‖∑ m ∈ s with A / (↑(m : ℕ) : ℝ) ^ 2 ∈ Set.Ioo (k + ρ) (k + 1 - ρ), sievePhase 1 (A / m)‖ ≤
      1 / ρ := by
  let t := s.filter fun m : ℕ ↦ A / (m : ℝ) ^ 2 ∈ Set.Ioo (k + ρ) (k + 1 - ρ)
  change ‖∑ m ∈ t, sievePhase 1 (A / m)‖ ≤ _
  by_cases ht : t.Nonempty
  · obtain ⟨ha₁, ha₂⟩ := Finset.mem_filter.mp (t.min'_mem ht)
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_filter.mp (t.max'_mem ht)
    have hm (m : ℕ) (h : t.min' ht ≤ m) (h' : m ≤ t.max' ht) : m ∈ s := hs.out ha₁ hb₁ ⟨h, h'⟩
    have hd (m : ℕ) (h : t.min' ht ≤ m) (h' : m ≤ t.max' ht) :
      A / (m : ℝ) ^ 2 ∈ Set.Ioo (k + ρ) (k + 1 - ρ) := by
      have he := hp m (hm m h h')
      have hf := hp _ ha₁
      exact
        ⟨hb₂.1.trans_le
            (div_le_div_of_nonneg_left ha.le (sq_pos_of_pos he)
              (pow_le_pow_left₀ he.le (Nat.cast_le.mpr h') 2)),
          lt_of_le_of_lt
            (div_le_div_of_nonneg_left ha.le (sq_pos_of_pos hf)
              (pow_le_pow_left₀ hf.le (Nat.cast_le.mpr h) 2))
            ha₂.2⟩
    have heq : t = Finset.Icc (t.min' ht) (t.max' ht) := by
      refine Finset.Subset.antisymm (fun m h ↦ Finset.mem_Icc.mpr ⟨t.min'_le m h, t.le_max' m h⟩) ?_
      intro m h
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp h
      exact Finset.mem_filter.mpr ⟨hm m h₁ h₂, hd m h₁ h₂⟩
    rw [heq]
    exact
      reciprocal_band_Icc ha hr hl (t.min'_le _ (t.max'_mem ht)) (fun m h h' ↦ hp m (hm m h h')) hd
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.sum_empty, norm_zero]
    exact (one_div_pos.mpr hr).le

/-- Counting positive integers up to U suffices for the diagonal
term and the large curvature case of the reciprocal estimate. -/
theorem reciprocal_interval_card {s : Finset ℕ} {U : ℝ} (hu : 0 < U)
    (hi : ∀ m ∈ s, (m : ℝ) ∈ Set.Ioc (U / 2) U) : (s.card : ℝ) ≤ U := by
  have hp : ∀ m ∈ s, (0 : ℝ) < m := fun m h ↦ (half_pos hu).trans (hi m h).1
  have hc : s ⊆ Finset.Ioc 0 ⌊U⌋₊ := fun m h ↦
    Finset.mem_Ioc.mpr ⟨Nat.cast_pos.mp (hp m h), Nat.le_floor (hi m h).2⟩
  have he := Finset.card_le_card hc
  rw [Nat.card_Ioc, Nat.sub_zero] at he
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le hu.le)

/-- Every integer interval in (U/2,U] satisfies the reciprocal
sum estimate with constants 7 and 5. This discharges the analytic
input to the fixed-gcd bilinear inequality. -/
theorem reciprocal_interval {s : Finset ℕ} {U : ℝ} (hu : 0 < U) (hs : Set.OrdConnected (s : Set ℕ))
    (hi : ∀ m ∈ s, (m : ℝ) ∈ Set.Ioc (U / 2) U) : ReciprocalBound s U := by
  have hp : ∀ m ∈ s, (0 : ℝ) < m := fun m h ↦ (half_pos hu).trans (hi m h).1
  exact
    reciprocal_of_bands hu (reciprocal_interval_card hu hi) hi
      (fun _ _ ha hr hl ↦ reciprocal_band_sum hs hp ha hr hl)

/-- The fixed-gcd estimate (E3) on any outer integer interval
in (U/2,U]. The coefficient vectors are arbitrary and the balanced
width W is specified solely by positivity and its cubic equation. -/
theorem sieve_bilinear_interval {s : Finset ℕ} {t : Finset (ℕ × ℕ)} {D V U A W : ℝ} {l : ℕ}
    (hd : 0 < D) (hv : 0 < V) (hl : 0 < l) (hp : ∀ p ∈ t, RatioPair D V l p) (hu : 0 < U)
    (ha : U ^ 3 ≤ A) (hw : 0 < W) (hb : W ^ 3 * (A * D / (U * V)) = U ^ 2 * (D * V / (l : ℝ) ^ 2))
    (a : ℕ → ℂ) (B : ℕ × ℕ → ℂ) (hs : Set.OrdConnected (s : Set ℕ))
    (hi : ∀ m ∈ s, (m : ℝ) ∈ Set.Ioc (U / 2) U) :
    ‖∑ m ∈ s, a m * ∑ p ∈ t, B p * sievePhase 1 (A * p.1 / ((m : ℝ) * p.2))‖ ≤
      Real.sqrt (∑ m ∈ s, ‖a m‖ ^ 2) * Real.sqrt (∑ p ∈ t, ‖B p‖ ^ 2) *
        (Real.sqrt (D * V / (l : ℝ) ^ 2 / W) * (3.61 * Real.sqrt U + 6.8 * W)) := by
  by_cases ht : t.Nonempty
  · exact
      sieve_reciprocal_block hd hv hl hp ht hu ha hw hb a B (reciprocal_interval_card hu hi)
        (reciprocal_interval hu hs hi)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.sum_empty, mul_zero,
      Finset.sum_const_zero, norm_zero, Real.sqrt_zero, zero_mul, le_refl]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
