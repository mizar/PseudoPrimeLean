/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineCubicEnergy
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! # Local convolution evaluation for the Appendix A boundary -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Evaluate a cubic height with its piece index fixed before traversing a block. -/
private def boundaryPieceHeight (k : ℕ) : ℕ → ℤ :=
  refinedLocalHeight k (refinedKnots[k]?.getD 0) (refinedKnots[k + 1]?.getD 0)
    (refinedKnots[k + 2]?.getD 0) (refinedKnots[k + 3]?.getD 0)

/-- A cubic interval with matching endpoint piece indices uses one local evaluator. -/
private theorem boundary_piece_height_eq {a b k i : ℕ} (ha : 0 < a) (hb : b ≤ 66560)
    (hl : refinedCubicPieceIndex a = k) (hr : refinedCubicPieceIndex b = k) (hlower : a ≤ i)
    (hupper : i ≤ b) : boundaryPieceHeight k i = refinedSplineSample i :=
  refined_local_height_eq (ha.trans_le hlower) (hupper.trans hb)
    (le_antisymm ((refined_cubic_index_monotone hupper).trans_eq hr)
      (hl.ge.trans (refined_cubic_index_monotone hlower)))

/-- Sum products on an interval whose two factors each stay in one cubic piece. -/
public def boundaryPieceBlock (k start len left right : ℕ) : ℤ :=
  let f := boundaryPieceHeight left
  let g := boundaryPieceHeight right
  ((List.range len).map (fun i ↦ f (start + i + 1) * g (k - (start + i) + 1))).sum

/-- The piece-local block represents the exact corresponding signed convolution sum. -/
public theorem boundary_piece_block_eq {k start len left right : ℕ} (hstart : start + len ≤ k + 1)
    (hk : k + 1 ≤ 66560) (hl : refinedCubicPieceIndex (start + 1) = left)
    (hl' : refinedCubicPieceIndex (start + len) = left)
    (hr : refinedCubicPieceIndex (k + 2 - (start + len)) = right)
    (hr' : refinedCubicPieceIndex (k - start + 1) = right) :
    boundaryPieceBlock k start len left right =
      ∑ i ∈ Finset.range len,
        refinedSplineSample (start + i + 1) * refinedSplineSample (k - (start + i) + 1) := by
  unfold boundaryPieceBlock
  rw [integer_sum_map_range]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hil := Finset.mem_range.mp hi
  have hleft : start + i + 1 ≤ start + len := Nat.add_le_add_left hil _
  have hle : start + i ≤ k := Nat.le_of_succ_le_succ (hleft.trans hstart)
  have hright : k + 2 - (start + len) ≤ k - (start + i) + 1 := by
    apply (Nat.sub_le_sub_left hleft (k + 2)).trans
    rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub hle]
  exact
    congrArg₂ (· * ·)
      (boundary_piece_height_eq (a := start + 1) (b := start + len) (Nat.succ_pos _)
        (hstart.trans hk) hl hl' (Nat.succ_le_succ (Nat.le_add_right start i)) hleft)
      (boundary_piece_height_eq (a := k + 2 - (start + len)) (b := k - start + 1)
        (Nat.sub_pos_of_lt (Nat.lt_succ_of_le hstart))
        (Nat.succ_le_succ (Nat.sub_le ..) |>.trans hk) hr hr' hright
        (Nat.succ_le_succ (Nat.sub_le_sub_left (Nat.le_add_right start i) k)))

end PseudoPrime.PrimeTestBounds.MillerRabin
