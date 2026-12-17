/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCredit
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCredit
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidBoundary

/-! # Cancelling the primitive at each moving endpoint -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

variable {w : ShortRow} {k : ℕ}

private theorem edge_eq {n : ℕ} {t : ℝ} (hn : n < w.s * w.n) (ht : t = n / 100) (r : Bool) :
    w.midSpline r t = (w.midNode r n : ℝ) / w.W := by rw [ht, midSpline, at_grid_knot hn]

private theorem edge_value {n : ℕ} {t : ℝ} (hk : k < w.s * w.n) (hn : n < w.s * w.n)
    (ht : t = n / 100) (hm : t ∈ Set.Icc ((k : ℝ) / 100) (((k : ℝ) + 1) / 100)) (Z : ℚ) :
    arcValue (w.arcSlope true k) (w.arcSlope false k) (w.arcIntercept true k)
        (w.arcIntercept false k) Z t =
      cellMain (w.arcSlope true k) t ((w.midNode true n : ℝ) / w.W) -
          cellMain (w.arcSlope false k) t ((w.midNode false n : ℝ) / w.W) +
        w.arcPenalty k n Z := by
  have hf := (arc_line true hk hm).symm.trans (edge_eq hn ht true)
  have hg := (arc_line false hk hm).symm.trans (edge_eq hn ht false)
  dsimp only at hf hg
  unfold arcValue
  rw [show
      (w.arcSlope true k - w.arcSlope false k) * t +
          (w.arcIntercept true k - w.arcIntercept false k) =
        (w.arcSlope true k * t + w.arcIntercept true k) -
          (w.arcSlope false k * t + w.arcIntercept false k)
      by ring,
    hf, hg]
  unfold arcPenalty cellMain arcSlope
  dsimp only
  push_cast
  ring

/-- The fixed terms at a grid endpoint depend on whether the covered
or the free primitive cancels. Combine them with the rational credit. -/
def arcTotal (w : ShortRow) (k j i : ℕ) (z : ℤ) (Z : ℚ) (left : Bool) : ℚ :=
  w.arcCredit k j i z + w.arcReverse left k + w.arcPenalty k (if left then k else k + 1) Z

/-- At the left endpoint the free primitive cancels, leaving the
reverse difference of the covered one and its rational lower bound. -/
theorem Valid.arc_start (hw : w.Valid) (hl : w.s * w.n = 2100) (hk : k + 1 < 2100) (j i : ℕ) (z : ℤ)
    (Z : ℚ) :
    (w.arcTotal k j i z Z true : ℝ) ≤
      w.arcBase (w.arcPrefix z) (w.arcLeft k j) (w.arcRight k i) (w.arcSlope true 1210)
          (w.arcSlope false 2099) +
        arcValue (w.arcSlope true k) (w.arcSlope false k) (w.arcIntercept true k)
          (w.arcIntercept false k) Z (k / 100) := by
  have ha : k < w.s * w.n := hl.symm ▸ Nat.lt_of_succ_lt hk
  have hb : k + 1 < w.s * w.n := hl.symm ▸ hk
  have he : ((k : ℝ) + 1) / 100 = ((k + 1 : ℕ) : ℝ) / 100 := by rw [Nat.cast_succ]
  have hab : (k : ℝ) / 100 ≤ (k + 1) / 100 := by linarith only
  rw [arc_credit_eq hl, edge_eq hb he true, edge_eq ha rfl false,
    edge_value ha ha rfl (Set.left_mem_Icc.mpr hab)]
  simp only [arcTotal, ite_true, Rat.cast_add]
  linarith only [reverse_le hw true (Nat.lt_of_succ_lt hk)]

/-- At the right endpoint the covered primitive cancels, leaving the
reverse difference of the free one and its rational lower bound. -/
theorem Valid.arc_end (hw : w.Valid) (hl : w.s * w.n = 2100) (hk : k + 1 < 2100) (j i : ℕ) (z : ℤ)
    (Z : ℚ) :
    (w.arcTotal k j i z Z false : ℝ) ≤
      w.arcBase (w.arcPrefix z) (w.arcLeft k j) (w.arcRight k i) (w.arcSlope true 1210)
          (w.arcSlope false 2099) +
        arcValue (w.arcSlope true k) (w.arcSlope false k) (w.arcIntercept true k)
          (w.arcIntercept false k) Z (((k : ℝ) + 1) / 100) := by
  have ha : k < w.s * w.n := hl.symm ▸ Nat.lt_of_succ_lt hk
  have hb : k + 1 < w.s * w.n := hl.symm ▸ hk
  have he : ((k : ℝ) + 1) / 100 = ((k + 1 : ℕ) : ℝ) / 100 := by rw [Nat.cast_succ]
  have hab : (k : ℝ) / 100 ≤ (k + 1) / 100 := by linarith only
  rw [arc_credit_eq hl, edge_eq hb he true, edge_eq ha rfl false,
    edge_value ha hb he (Set.right_mem_Icc.mpr hab)]
  simp only [arcTotal, Bool.false_eq_true, ite_false, Rat.cast_add]
  linarith only [reverse_le hw false (Nat.lt_of_succ_lt hk)]

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
