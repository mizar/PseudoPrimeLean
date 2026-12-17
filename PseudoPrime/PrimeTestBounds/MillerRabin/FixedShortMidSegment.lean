/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidTick
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRowTransfer

/-! # Covered and free trace segments for the middle estimates -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- Integer numerator at knot k. A covered base contributes three
times the lag, while an unknown base uses the smaller signed weight. -/
def midNode (a : ShortRow) (covered : Bool) (k : ℕ) : ℤ :=
  if covered then 3 * a.lag k else a.tailNode 3 k

/-- Slope numerator of the selected trace over one hundredth. -/
def midSlope (a : ShortRow) (covered : Bool) (k : ℕ) : ℤ :=
  100 * (a.midNode covered (k + 1) - a.midNode covered k)

/-- Linear interpolation of the normalized middle nodes, used on
either side of the cutoff in the corrected integral comparison. -/
noncomputable def midSpline (a : ShortRow) (covered : Bool) : ℝ → ℝ :=
  cellSpline (a.s * a.n) (1 / 100) (fun i ↦ (a.midNode covered i : ℝ) / a.W)

variable {a : ShortRow}

/-- The covered spline uses exactly three times the normalized knots. -/
theorem mid_covered (a : ShortRow) :
    a.midSpline true = cellSpline (a.s * a.n) (1 / 100) (fun k ↦ 3 * a.node k) := by
  unfold midSpline
  congr 1
  funext k
  simp only [midNode, ite_true, node, Int.cast_mul, Int.cast_ofNat, mul_div_assoc]

/-- The free spline equals the lower trace used in the row transfer. -/
theorem Valid.mid_free (ha : a.Valid) : a.midSpline false = a.free := by
  unfold midSpline free
  congr 1
  funext k
  have hw : 0 < (a.W : ℝ) := Nat.cast_pos.mpr ha.positive
  simp only [midNode, Bool.false_eq_true, ite_false, tailNode, node]
  push_cast
  rw [← mul_div_assoc, ← neg_div, min_div_div_right hw.le]

private theorem mid_line (r : Bool) (k : ℕ) (hk : k < a.s * a.n) :
    Set.EqOn (a.midSpline r)
      (fun t ↦
        (a.midSlope r k : ℝ) / a.W * t +
          ((a.midNode r k : ℝ) / a.W - (a.midSlope r k : ℝ) / a.W * (k / 100)))
      (Set.Icc (k / 100) (((k : ℝ) + 1) / 100)) := by
  intro t ht
  have h :=
    cellSpline_line (by norm_num only : (0 : ℝ) < 1 / 100) hk
      (by
        apply le_of_eq; ring : 1 / 100 * (k : ℝ) ≤ k / 100)
      (by
        apply le_of_eq; ring : ((k : ℝ) + 1) / 100 ≤ 1 / 100 * (k + 1))
      (fun i ↦ (a.midNode r i : ℝ) / a.W) ht
  dsimp only at h ⊢
  unfold midSpline midSlope
  rw [h]
  push_cast
  ring

/-- Apply the corrected integrated psi estimate above 12.1 and insert
the two exact endpoint numerators into the rounded segment bound. -/
theorem Valid.mid_segment (ha : a.Valid) (hl : a.s * a.n = 2100) (hrh : RiemannHypothesis)
    (r : Bool) (k : ℕ) (hlo : 1210 ≤ k) (hk : k < 2100) :
    LogCellLower (a.midSpline r) (Real.log (2 * Real.pi)) (k / 100) (((k : ℝ) + 1) / 100)
      (a.midSlope r k / (a.W : ℝ)) (a.midSlope r k / (a.W : ℝ))
      ((midTick k (a.midSlope r k) (a.midNode r k) (a.midNode r (k + 1)) : ℝ) / gammaScale /
        a.W) := by
  have hab : (k : ℝ) / 100 ≤ (k + 1) / 100 := by linarith only
  have he := mid_line (a := a) r k (hl.symm ▸ hk)
  have hx := he (Set.left_mem_Icc.mpr hab)
  have hy := he (Set.right_mem_Icc.mpr hab)
  dsimp only at hx hy
  have hx' : a.midSpline r (k / 100) = (a.midNode r k : ℝ) / a.W := by
    rw [hx]
    ring
  have hy' : a.midSpline r (((k : ℝ) + 1) / 100) = (a.midNode r (k + 1) : ℝ) / a.W := by
    rw [hy, midSlope]
    push_cast
    ring
  have h :=
    logCellLower_affine hab (M := 0.049) (c := Real.log (2 * Real.pi))
      (fun t ht ↦
        (integratedPsiError_corrected hrh
            (by
              have hc : (1210 : ℝ) ≤ k := by exact_mod_cast hlo
              linarith only [hc, ht.1])).le)
      _ _ he
  unfold LogCellLower at h ⊢
  apply le_trans _ h
  apply add_le_add_left
  rw [hx', hy', show ((k : ℝ) + 1) / 100 - k / 100 = 1 / 100 by ring]
  exact mid_tick_le hk (Nat.cast_pos.mpr ha.positive) _ _ _

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
