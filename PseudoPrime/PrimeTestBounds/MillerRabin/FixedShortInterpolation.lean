/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/


module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMirror

/-! # Interpolation of autocorrelations of repeated heights -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The signed numerator at lag k, without normalization. Heights outside
the first N entries do not affect the sum. -/
def lagNumerator (N : ℕ) (z : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (N - k), z i * z (i + k)

private theorem lag_full {N : ℕ} {z : ℕ → ℤ} (hz : ∀ i, N ≤ i → z i = 0) (k : ℕ) :
    lagNumerator N z k = ∑ i ∈ Finset.range N, z i * z (i + k) := by
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le N k)) ?_
  intro i _ hi
  have h := le_of_not_gt (mt Finset.mem_range.mpr hi)
  rw [hz _ (Nat.sub_le_iff_le_add.mp h), mul_zero]

private theorem sum_blocks (N s : ℕ) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.range (s * N), f x =
      ∑ i ∈ Finset.range N, ∑ t ∈ Finset.range s, f (s * i + t) := by
  induction N with
  | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty]
  | succ N ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem lag_block {s r : ℕ} (hr : r < s) (z : ℕ → ℤ) (i j : ℕ) :
    ∑ t ∈ Finset.range s, z ((s * i + t) / s) * z ((s * i + t + (s * j + r)) / s) =
      (↑(s - r) : ℤ) * (z i * z (i + j)) + (r : ℤ) * (z i * z (i + (j + 1))) := by
  have hs := Nat.zero_lt_of_lt hr
  let f (t : ℕ) := z ((s * i + t) / s) * z ((s * i + t + (s * j + r)) / s)
  have h₁ (t : ℕ) (ht : t < s - r) : f t = z i * z (i + j) := by
    have h := Nat.add_lt_of_lt_sub ht
    dsimp only [f]
    rw [Nat.mul_add_div hs, Nat.div_eq_of_lt (ht.trans_le (Nat.sub_le s r)), add_zero,
      show s * i + t + (s * j + r) = s * (i + j) + (t + r) by ring,
      Nat.mul_add_div hs, Nat.div_eq_of_lt h, add_zero]
  have h₂ (t : ℕ) (ht : t < r) : f (s - r + t) = z i * z (i + (j + 1)) := by
    have h : s - r + t < s := (Nat.add_lt_add_left ht (s - r)).trans_eq
      (Nat.sub_add_cancel hr.le)
    have he : s * i + (s - r + t) + (s * j + r) = s * (i + (j + 1)) + t := by
      linear_combination Nat.sub_add_cancel hr.le
    dsimp only [f]
    rw [Nat.mul_add_div hs, Nat.div_eq_of_lt h, add_zero, he, Nat.mul_add_div hs,
      Nat.div_eq_of_lt (ht.trans hr), add_zero]
  have he := Finset.sum_range_add f (s - r) r
  rw [Nat.sub_add_cancel hr.le, Finset.sum_congr rfl (fun t ht ↦ h₁ t (Finset.mem_range.mp ht)),
    Finset.sum_congr rfl (fun t ht ↦ h₂ t (Finset.mem_range.mp ht))] at he
  simpa only [Finset.sum_const, Finset.card_range, Int.nsmul_eq_mul] using he

/-- Repeating each height s times linearly interpolates the coarse lag
numerators. In each block s-r entries pair with lag j and r with lag j+1.
The zero extension also handles the final incomplete overlap. -/
theorem lag_repeat {N s r : ℕ} {z : ℕ → ℤ} (hz : ∀ i, N ≤ i → z i = 0)
    (hr : r < s) (j : ℕ) :
    lagNumerator (s * N) (fun i ↦ z (i / s)) (s * j + r) =
      (↑(s - r) : ℤ) * lagNumerator N z j + (r : ℤ) * lagNumerator N z (j + 1) := by
  have h (i : ℕ) (hi : s * N ≤ i) : z (i / s) = 0 :=
    hz _ ((Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt hr)).mpr ((Nat.mul_comm N s).le.trans hi))
  rw [lag_full h, sum_blocks, lag_full hz, lag_full hz, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ lag_block hr z i j

/-- Expand the packed coarse lags onto the fine mesh by integer linear
interpolation. At lag zero the result is s times the coarse energy. -/
def expandedLag (N s : ℕ) (v : ℤ) (k : ℕ) : ℤ :=
  (↑(s - k % s) : ℤ) * squareLag N v (k / s) + (↑(k % s) : ℤ) * squareLag N v (k / s + 1)

/-- One coarse square provides every numerator of the repeated grid.
Write k as its quotient times s plus its remainder and use the block identity. -/
theorem MirrorGrid.expanded {N A s : ℕ} {z : ℕ → ℤ} (h : MirrorGrid N z A)
    (hz : ∀ i, N ≤ i → z i = 0) (hs : 0 < s) {v : ℤ}
    (hv : signedPack (2 ^ 96) N z ^ 2 = v) (k : ℕ) :
    lagNumerator (s * N) (fun i ↦ z (i / s)) k = expandedLag N s v k := by
  have he := lag_repeat hz (Nat.mod_lt k hs) (k / s)
  rw [Nat.div_add_mod] at he
  rw [he, expandedLag, h.lag hv, h.lag hv]
  rfl

private theorem expanded_lag_cell {s r : ℕ} (hs : 0 < s) (hr : r ≤ s)
    (N j : ℕ) (v : ℤ) :
    expandedLag N s v (s * j + r) =
      (↑(s - r) : ℤ) * squareLag N v j + (r : ℤ) * squareLag N v (j + 1) := by
  rcases hr.eq_or_lt with he | ht
  · subst r
    rw [← Nat.mul_succ]
    simp only [expandedLag, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hs,
      Nat.sub_zero, Nat.sub_self, Int.natCast_zero, zero_mul, zero_add, add_zero]
  · rw [expandedLag, Nat.mul_add_div hs, Nat.div_eq_of_lt ht, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

/-- All fine lags in a block have the same signed difference, including
the last step into the next block. Thus one product per block suffices. -/
theorem expanded_drop {s : ℕ} (hs : 0 < s) (N : ℕ) (v : ℤ) (k : ℕ) :
    expandedLag N s v k - expandedLag N s v (k + 1) = squareDrop N v (k / s) := by
  have hr := Nat.mod_lt k hs
  have h₀ := expanded_lag_cell hs hr.le N (k / s) v
  have h₁ := expanded_lag_cell hs hr N (k / s) v
  rw [Nat.div_add_mod] at h₀
  rw [Nat.add_succ, Nat.div_add_mod] at h₁
  rw [h₀, h₁, squareDrop, Int.natCast_sub hr.le, Int.natCast_sub hr, Nat.cast_succ]
  ring

/-- A block total of either checked column is independent of the grid
heights. The same totals apply to every row using stride s. -/
def gammaBlock (s j : ℕ) (g : ℕ → ℕ) : ℤ :=
  ∑ r ∈ Finset.range s, (g (s * j + r) : ℤ)

/-- The signed dot product on the repeated grid equals a coarse dot
product using one selected column sum per block, even for negative drops. -/
theorem gamma_dot_blocks {s : ℕ} (hs : 0 < s) (N : ℕ) (d : ℕ → ℤ) :
    gammaDot (s * N) (fun k ↦ d (k / s)) =
      ∑ j ∈ Finset.range N, d j *
        (if 0 < d j then gammaBlock s j gammaUpper else gammaBlock s j gammaLower) := by
  rw [gammaDot, sum_blocks]
  apply Finset.sum_congr rfl
  intro j _
  split
  · next hp =>
    rw [gammaBlock, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Nat.mul_add_div hs, Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero, ite_eq_left hp]
  · next hp =>
    rw [gammaBlock, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Nat.mul_add_div hs, Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero, ite_eq_right hp]

variable {N A s : ℕ} {z : ℕ → ℤ} {v : ℤ}

/-- Dividing the expanded numerator by its positive origin gives the
normalized grid knot used in the signed explicit formula. -/
theorem MirrorGrid.expanded_knot (h : MirrorGrid N z A)
    (hz : ∀ i, N ≤ i → z i = 0) (hs : 0 < s) (hv : signedPack (2 ^ 96) N z ^ 2 = v) (k : ℕ) :
    gridLag (s * N) (fun i ↦ (z (i / s) : ℝ)) k =
      (expandedLag N s v k : ℝ) / expandedLag N s v 0 := by
  rw [← h.expanded hz hs hv k, ← h.expanded hz hs hv 0]
  simp only [lagNumerator, gridLag, Nat.sub_zero, Nat.add_zero, Int.cast_sum, Int.cast_mul, sq]

/-- A coarse mirror square with checked energy and drop bound yields the
gamma correction of the repeated grid, using the same table as stride one. -/
theorem MirrorGrid.expanded_gamma (h : MirrorGrid N z A)
    (hz : ∀ i, N ≤ i → z i = 0) (hs : 0 < s) (hv : signedPack (2 ^ 96) N z ^ 2 = v)
    {m W D : ℕ} (hn : s * N ≤ 2100) (hm : m ≤ s * N)
    (hw : 0 < W) (he : expandedLag N s v 0 = W) (hd : ∀ j < N, squareDrop N v j ≤ D) :
    W * compactEvenGamma (gridCorrelation (s * N) (1 / 100) (fun i ↦ (z (i / s) : ℝ))) ≤
      (gammaBudget (s * N) m W D (fun k ↦ squareDrop N v (k / s)) : ℝ) := by
  refine grid_gamma_budget hn hm hw ?_ ?_ ?_
  · have ha : (0 : ℝ) < expandedLag N s v 0 := by
      rw [he, Int.cast_natCast]
      exact Nat.cast_pos.mpr hw
    rw [← h.expanded hz hs hv 0] at ha
    simpa only [lagNumerator, Nat.sub_zero, Nat.add_zero, Int.cast_sum, Int.cast_mul, sq] using ha
  · intro k
    rw [gridDrop, h.expanded_knot hz hs hv, h.expanded_knot hz hs hv, ← sub_div,
      ← Int.cast_sub, expanded_drop hs, he, Int.cast_natCast]
  · intro k hk
    exact hd _ ((Nat.div_lt_iff_lt_mul hs).mpr (hk.trans_eq (Nat.mul_comm s N)))

end PseudoPrime.PrimeTestBounds.MillerRabin
