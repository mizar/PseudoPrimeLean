/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryPieces
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryPieces
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Check a consecutive partition of the boundary convolution -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- One interval in a boundary convolution partition. Each factor is
evaluated in the indicated cubic piece throughout the interval. -/
structure BoundarySegment where
  /-- Number of terms in the interval. -/
  width : ℕ
  /-- Cubic piece index of the first factor. -/
  left : ℕ
  /-- Cubic piece index of the reflected factor. -/
  right : ℕ

/-- Check the endpoints of each segment, then return the length and sum
of the resulting consecutive interval. An invalid segment gives no result. -/
def boundaryPartitionCheck (k start : ℕ) : List BoundarySegment → Option (ℕ × ℤ)
  | [] => some (0, 0)
  | row :: rest =>
    if
        start + row.width ≤ k + 1 ∧
          k + 1 ≤ 66560 ∧
          refinedCubicPieceIndex (start + 1) = row.left ∧
          refinedCubicPieceIndex (start + row.width) = row.left ∧
          refinedCubicPieceIndex (k + 2 - (start + row.width)) = row.right ∧
          refinedCubicPieceIndex (k - start + 1) = row.right then
      (boundaryPartitionCheck k (start + row.width) rest).map fun (len, total) ↦
        (row.width + len, boundaryPieceBlock k start row.width row.left row.right + total)
    else none

/-- A successful partition check certifies the exact signed convolution
sum over the consecutive interval of the returned length. -/
theorem boundary_partition_check_eq {k start len : ℕ} {total : ℤ} {rows : List BoundarySegment}
    (h : boundaryPartitionCheck k start rows = some (len, total)) :
    (∑ i ∈ Finset.range len,
        refinedSplineSample (start + i + 1) * refinedSplineSample (k - (start + i) + 1)) =
      total := by
  induction rows generalizing start len total with
  | nil =>
    simp only [boundaryPartitionCheck, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Finset.sum_range_zero]
  | cons row rows ih =>
    unfold boundaryPartitionCheck at h
    split at h
    next hrow =>
      rcases hrow with ⟨hstart, hk, hl, hl', hr, hr'⟩
      cases htail : boundaryPartitionCheck k (start + row.width) rows with
      | none => simp only [htail, Option.map_none, reduceCtorEq] at h
      | some pair =>
        obtain ⟨width, subtotal⟩ := pair
        simp only [htail, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [Finset.sum_range_add, boundary_piece_block_eq hstart hk hl hl' hr hr']
        simp only [← Nat.add_assoc, ih htail]
    next => contradiction

end PseudoPrime.PrimeTestBounds.MillerRabin
