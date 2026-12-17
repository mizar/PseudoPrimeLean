/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailTick

/-! # Coarse trace segments with integer numerators -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- The signed minimum at knot k in units of the row weight.
This is the numerator used to interpolate the lower trace. -/
def tailNode (a : ShortRow) (r k : ℕ) : ℤ :=
  min ((r : ℤ) * a.lag k) (-a.lag k)

/-- Numerator of the derivative between consecutive knots at distance 0.01. -/
def tailSlope (a : ShortRow) (r k : ℕ) : ℤ :=
  100 * (a.tailNode r (k + 1) - a.tailNode r k)

variable {a : ShortRow}

private theorem trace_node (ha : a.Valid) (r k : ℕ) :
    min (r * a.node k) (-a.node k) = (a.tailNode r k : ℝ) / a.W := by
  have hw : 0 < (a.W : ℝ) := Nat.cast_pos.mpr ha.positive
  unfold node tailNode
  push_cast
  rw [← mul_div_assoc, ← neg_div, min_div_div_right hw.le]

private theorem trace_line (ha : a.Valid) (r k : ℕ) (hk : k < a.s * a.n) :
    Set.EqOn (a.lowerTrace r)
      (fun t ↦
        (a.tailSlope r k : ℝ) / a.W * t +
          ((a.tailNode r k : ℝ) / a.W - (a.tailSlope r k : ℝ) / a.W * (k / 100)))
      (Set.Icc (k / 100) (((k : ℝ) + 1) / 100)) := by
  intro t ht
  have h :=
    cellSpline_line (by norm_num only : (0 : ℝ) < 1 / 100) hk
      (by
        apply le_of_eq; ring : 1 / 100 * (k : ℝ) ≤ k / 100)
      (by
        apply le_of_eq; ring : ((k : ℝ) + 1) / 100 ≤ 1 / 100 * (k + 1))
      (fun i ↦ min (r * a.node i) (-a.node i)) ht
  dsimp only at h ⊢
  unfold lowerTrace tailSlope
  rw [h, trace_node ha, trace_node ha]
  push_cast
  ring

/-- Apply the plain integrated psi estimate above 12.1 and insert
the two exact endpoint numerators into the rounded segment bound. -/
theorem Valid.tail_segment (ha : a.Valid) (hl : a.s * a.n = 1600) (hrh : RiemannHypothesis)
    (r k : ℕ) (hlo : 1210 ≤ k) (hk : k < 1600) :
    LogCellLower (a.lowerTrace r) 0 (k / 100) (((k : ℝ) + 1) / 100) (a.tailSlope r k / (a.W : ℝ))
      (a.tailSlope r k / (a.W : ℝ))
      ((tailTick k (a.tailSlope r k) (a.tailNode r k) (a.tailNode r (k + 1)) : ℝ) / gammaScale /
        a.W) := by
  have hab : (k : ℝ) / 100 ≤ (k + 1) / 100 := by linarith only
  have he := trace_line ha r k (hl.symm ▸ hk)
  have hx := he (Set.left_mem_Icc.mpr hab)
  have hy := he (Set.right_mem_Icc.mpr hab)
  dsimp only at hx hy
  have hx' : a.lowerTrace r (k / 100) = (a.tailNode r k : ℝ) / a.W := by
    rw [hx]
    ring
  have hy' : a.lowerTrace r (((k : ℝ) + 1) / 100) = (a.tailNode r (k + 1) : ℝ) / a.W := by
    rw [hy, tailSlope]
    push_cast
    ring
  have h :=
    logCellLower_affine hab (M := 0.104) (c := 0)
      (fun t ht ↦
        (integratedPsiError_plain hrh
            (by
              have hc : (1210 : ℝ) ≤ k := by exact_mod_cast hlo
              linarith only [hc, ht.1])).le)
      _ _ he
  unfold LogCellLower at h ⊢
  apply le_trans _ h
  apply add_le_add_left
  rw [hx', hy', show ((k : ℝ) + 1) / 100 - k / 100 = 1 / 100 by ring]
  exact tail_tick_le hk (Nat.cast_pos.mpr ha.positive) _ _ _

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
