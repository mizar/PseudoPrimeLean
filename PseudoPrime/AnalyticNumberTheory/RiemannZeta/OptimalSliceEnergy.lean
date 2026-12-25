/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCellEnergy

/-! # Reassembling the frequency cells -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Cauchy–Schwarz against the constant vector bounds the square
of a finite complex sum by its length times the sum of squares. -/
private theorem cell_cauchy (c : Finset ℕ) (f : ℕ → ℂ) :
    ‖∑ k ∈ c, f k‖ ^ 2 ≤ (c.card : ℝ) * ∑ k ∈ c, ‖f k‖ ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq c (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖f k‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h

/-- Partition the columns into cells. The sum of the local energy
bounds costs only a single factor equal to the number of cells. -/
theorem cell_energy_total {ι : Type} (s : Finset ℕ) (t : Finset ι) (B : ι → ℂ) (E : ℕ → ι → ℂ)
    (c : Finset ℕ) (g : ι → ℕ) (hg : ∀ i ∈ t, g i ∈ c) {C : ℝ}
    (hh :
      ∀ k ∈ c,
        (∑ m ∈ s, ‖∑ i ∈ t with g i = k, B i * E m i‖ ^ 2) ≤
          (∑ i ∈ t with g i = k, ‖B i‖ ^ 2) * C) :
    (∑ m ∈ s, ‖∑ i ∈ t, B i * E m i‖ ^ 2) ≤ (∑ i ∈ t, ‖B i‖ ^ 2) * ((c.card : ℝ) * C) := by
  let f := fun m k ↦ ∑ i ∈ t with g i = k, B i * E m i
  have hm (m : ℕ) : ‖∑ i ∈ t, B i * E m i‖ ^ 2 ≤ (c.card : ℝ) * ∑ k ∈ c, ‖f m k‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hg (fun i ↦ B i * E m i)]
    exact cell_cauchy c (f m)
  apply (Finset.sum_le_sum (s := s) (fun m _ ↦ hm m)).trans
  rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (Finset.sum_le_sum hh).trans
  rw [← Finset.sum_mul, Finset.sum_fiberwise_of_maps_to hg]

/-- A point in (1/2,2) belongs to one of ceil(1.5/w) cells.
The floor convention assigns shared boundaries to the right. -/
private theorem cell_index {x w : ℝ} (hw : 0 < w) (hx : x ∈ Set.Ioo (1 / 2) 2) :
    let k := ⌊(x - 1 / 2) / w⌋₊
    k ∈ Finset.range ⌈1.5 / w⌉₊ ∧ x ∈ Set.Icc (1 / 2 + k * w) (1 / 2 + k * w + w) := by
  intro k
  have hl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1.le) hw.le)
  have hu := Nat.lt_floor_add_one ((x - 1 / 2) / w)
  constructor
  · exact
      Finset.mem_range.mpr
        (Nat.lt_ceil.mpr
          (hl.trans_lt ((div_lt_div_iff_of_pos_right hw).mpr (by linarith only [hx.2]))))
  · rw [le_div_iff₀ hw] at hl
    rw [div_lt_iff₀ hw] at hu
    unfold k
    exact ⟨by linarith only [hl], by linarith only [hu]⟩

/-- The number of cells at balanced width is at most 11M/(2W)
when W ≤ M. No lower cutoff at W = 1 is needed. -/
private theorem cell_count {M W : ℝ} (hm : 0 < M) (hw : 0 < W) (hle : W ≤ M) :
    ((Finset.range ⌈1.5 / (W / (3 * M))⌉₊).card : ℝ) ≤ 11 * M / (2 * W) := by
  rw [Finset.card_range, div_div_eq_mul_div]
  apply
    (Nat.ceil_lt_add_one
        (div_nonneg (mul_nonneg (by norm_num only) (mul_nonneg (by norm_num only) hm.le))
          hw.le)).le.trans
  rw [div_mul_eq_div_div, div_add' _ _ _ hw.ne', div_le_div_iff_of_pos_right hw]
  linarith only [hle]

/-- Combine all cells of a fixed-gcd frequency slice. Assuming the
distinct-column estimate, this gives the squared operator bound in (E3)
for every positive W up to M, including W below one. -/
theorem sieve_slice_energy {s : Finset ℕ} {t : Finset (ℕ × ℕ)} {D V U F W : ℝ} {l : ℕ} (hd : 0 < D)
    (hv : 0 < V) (hl : 0 < l) (hp : ∀ p ∈ t, RatioPair D V l p) (hu : 0 < U) (hf : 0 < F)
    (hw : 0 < W) (hle : W ≤ D * V / (l : ℝ) ^ 2) (hb : W ^ 3 * F = U ^ 2 * (D * V / (l : ℝ) ^ 2))
    (B : ℕ × ℕ → ℂ) (E : ℕ → ℕ × ℕ → ℂ) (hs : (s.card : ℝ) ≤ U) (hn : ∀ m ∈ s, ∀ p ∈ t, ‖E m p‖ = 1)
    (hoff :
      ∀ q ∈ t,
        ∀ p ∈ t,
          p ≠ q →
            let d := |sieveRatio D V p - sieveRatio D V q|
            ‖cellGram s E q p‖ ≤ 7 * Real.sqrt (F * d) + 5 * U / Real.sqrt (F * d)) :
    (∑ m ∈ s, ‖∑ p ∈ t, B p * E m p‖ ^ 2) ≤
      (∑ p ∈ t, ‖B p‖ ^ 2) *
        (Real.sqrt (D * V / (l : ℝ) ^ 2 / W) * (3.61 * Real.sqrt U + 6.8 * W)) ^ 2 := by
  let M := D * V / (l : ℝ) ^ 2
  let w := W / (3 * M)
  let g := fun p ↦ ⌊(sieveRatio D V p - 1 / 2) / w⌋₊
  have hm : 0 < M := hw.trans_le hle
  have ht : 0 < 3 * M := mul_pos (by norm_num only) hm
  have hidx := fun p h ↦ cell_index (div_pos hw ht) (sieve_ratio_range hd hv (hp p h))
  refine
    le_trans ?_
      (mul_le_mul_of_nonneg_left (sieve_cell_factor hu hm hw (cell_count hm hw hle))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  refine cell_energy_total s t B E _ g (fun p h ↦ (hidx p h).1) fun k _ ↦ ?_
  let a := 1 / 2 + k * w
  have hi : ∀ p ∈ t.filter (fun p ↦ g p = k), p ∈ t := fun p h ↦ (Finset.mem_filter.mp h).1
  refine
    sieve_cell_energy hd hv hl (fun p h ↦ hp p (hi p h)) (a := a) (b := a + w) ?_
      (by linarith only : a + w - a ≤ w) hu hf (mul_div_cancel₀ W ht.ne') hb B E hs
      (fun m h p h' ↦ hn m h p (hi p h')) (fun q h p h' ↦ hoff q (hi q h) p (hi p h'))
  intro p h
  unfold a
  rw [← (Finset.mem_filter.mp h).2]
  exact (hidx p (hi p h)).2

/-- Pair the energy bound with any complex coefficients on the
outer variable. This is the final Cauchy–Schwarz step of (E3). -/
theorem cell_bilinear {ι : Type} (s : Finset ℕ) (t : Finset ι) (A : ℕ → ℂ) (B : ι → ℂ)
    (E : ℕ → ι → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (h : (∑ m ∈ s, ‖∑ p ∈ t, B p * E m p‖ ^ 2) ≤ (∑ p ∈ t, ‖B p‖ ^ 2) * C ^ 2) :
    ‖∑ m ∈ s, A m * ∑ p ∈ t, B p * E m p‖ ≤
      Real.sqrt (∑ m ∈ s, ‖A m‖ ^ 2) * Real.sqrt (∑ p ∈ t, ‖B p‖ ^ 2) * C := by
  have ha : 0 ≤ ∑ m ∈ s, ‖A m‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ ∑ p ∈ t, ‖B p‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  apply (norm_sum_le _ _).trans
  simp only [norm_mul]
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hc)
  rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc]
  exact
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun m ↦ ‖A m‖) (fun m ↦ ‖∑ p ∈ t, B p * E m p‖)).trans
      (mul_le_mul_of_nonneg_left h ha)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
