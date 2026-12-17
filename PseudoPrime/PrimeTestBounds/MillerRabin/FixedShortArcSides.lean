/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcSum
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcSum

/-! # Left and right estimates throughout a middle grid cell -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- Constant offset of the covered integral when the cut moves in
cell k. The complete sum through k pays the full final error. -/
noncomputable def arcLeft (w : ShortRow) (k j : ℕ) : ℝ :=
  w.arcSum true 1210 (j + 1) -
    cellMain (w.arcSlope true k) (((k : ℝ) + 1) / 100) (w.midSpline true (((k : ℝ) + 1) / 100))

/-- Constant offset of the free integral. Prepend one complete cell to
the remaining sum, charging the jump at the first knot to its right. -/
noncomputable def arcRight (w : ShortRow) (k i : ℕ) : ℝ :=
  w.arcSum false (k + 1) i + w.arcSum false k 0 -
      0.049 * |2 * (w.arcSlope false (k + 1) - w.arcSlope false k)| +
    cellMain (w.arcSlope false k) (k / 100) (w.midSpline false (k / 100))

variable {w : ShortRow} {k j i : ℕ} {t : ℝ}

/-- At an interior cut, use the full covered sum through the moving
cell and subtract the primitive at its right edge. -/
theorem Valid.arc_left (hw : w.Valid) (hl : w.s * w.n = 2100) (hrh : RiemannHypothesis)
    (hj : 1210 + j + 1 = k) (hk : k < 2100)
    (ht : t ∈ Set.Icc ((k : ℝ) / 100) (((k : ℝ) + 1) / 100)) :
    let p := w.arcSlope true k
    LogCellLower (w.midSpline true) (Real.log (2 * Real.pi)) 12.1 t (w.arcSlope true 1210) p
      (w.arcLeft k j + cellMain p t (p * t + w.arcIntercept true k)) := by
  have he : (1210 + j).succ = k := hj
  have h := hw.mid_sum hl hrh true 1210 j le_rfl (Nat.lt_of_succ_lt (he.symm ▸ hk))
  rw [← Nat.cast_succ, he, show (↑(1210 : ℕ) : ℝ) / 100 = 12.1 by norm_num only] at h
  have ha : (12.1 : ℝ) ≤ k / 100 := by
    rw [← hj]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  apply h.to_cut hrh ha ht (arc_line true (hl.symm ▸ hk))
  have h' := hw.arc_append hl true 1210 j k hj hk
  dsimp only [arcLeft, arcSlope, arcSum] at h' ⊢
  linarith only [h']

/-- At an interior cut, extend the complete free tail backwards.
The extra segment and its jump are charged uniformly over the cell. -/
theorem Valid.arc_right (hw : w.Valid) (hl : w.s * w.n = 2100) (hrh : RiemannHypothesis)
    (hk : 1210 ≤ k) (hi : k + 1 + i = 2099)
    (ht : t ∈ Set.Icc ((k : ℝ) / 100) (((k : ℝ) + 1) / 100)) :
    let q := w.arcSlope false k
    LogCellLower (w.midSpline false) (Real.log (2 * Real.pi)) t ((w.s * w.n : ℕ) * (1 / 100 : ℝ)) q
      (w.arcSlope false 2099) (w.arcRight k i - cellMain q t (q * t + w.arcIntercept false k)) := by
  have hh := (Nat.le_add_right (k + 1) i).trans hi.le
  have hp : k < 2100 := hh.trans (by decide)
  have h := hw.mid_sum hl hrh false (k + 1) i (Nat.le_succ_of_le hk) (hi.trans_lt (by decide))
  rw [Nat.cast_succ, hi,
    show ((↑(2099 : ℕ) : ℝ) + 1) / 100 = (w.s * w.n : ℕ) * (1 / 100 : ℝ) by
      rw [hl]; norm_num only] at h
  have ha : (12.1 : ℝ) ≤ k / 100 := by
    have hc : (1210 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [hc]
  have hb : ((k : ℝ) + 1) / 100 ≤ (w.s * w.n : ℕ) * (1 / 100 : ℝ) := by
    have hc : (k : ℝ) + 1 ≤ 2099 := by exact_mod_cast hh
    rw [hl, Nat.cast_ofNat]
    linarith only [hc]
  apply h.from_cut hrh ha ht hb (arc_line false (hl.symm ▸ hp))
  have h' := tick_cost hw false hp hl
  dsimp only [arcRight, arcSlope, arcSum, midSum] at h' ⊢
  linarith only [h']

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
