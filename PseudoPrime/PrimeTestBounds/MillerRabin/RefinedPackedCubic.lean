/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryPieces
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineCubicEnergy
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Pack samples within a single cubic spline piece -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Build a packed block one digit at a time, supplying the four knots once. -/
def refinedCubicLoop (piece : ℕ) (a b c d : ℤ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    (refinedLocalHeight piece a b c d (start + 1) + 2000000000000000).toNat +
      (2 ^ 128) * refinedCubicLoop piece a b c d (start + 1) n

private theorem refined_cubic_loop_digits (piece : ℕ) (a b c d : ℤ) (start len : ℕ) :
    refinedCubicLoop piece a b c d start len =
      Nat.ofDigits (2 ^ 128)
        (List.ofFn fun i : Fin len ↦
          (refinedLocalHeight piece a b c d (start + i.val + 1) + 2000000000000000).toNat) := by
  induction len generalizing start with
  | zero => rw [refinedCubicLoop, List.ofFn_zero, Nat.ofDigits_nil]
  | succ n ih =>
    rw [refinedCubicLoop, List.ofFn_succ, Nat.ofDigits_cons, ih (start + 1)]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.add_left_comm, Nat.add_comm]

/-- Pack a block using the four knots selected by its cubic piece. -/
def refinedCubicLoopPiece (start len piece : ℕ) : ℕ :=
  refinedCubicLoop piece (refinedKnots[piece]?.getD 0) (refinedKnots[piece + 1]?.getD 0)
    (refinedKnots[piece + 2]?.getD 0) (refinedKnots[piece + 3]?.getD 0) start len

/-- Computing with the explicit knots gives the same packed cubic piece. -/
theorem refined_cubic_loop_eq (start len piece : ℕ) :
    refinedCubicLoopPiece start len piece = refinedPackCubicPiece start len piece := by
  unfold refinedCubicLoopPiece refinedPackCubicPiece
  rw [refined_cubic_loop_digits, pack_nat_digits_eq]
  rfl

/-- A packed cubic interval agrees with the sample definition when its
endpoints lie in the specified piece and within the cubic range. -/
theorem refined_cubic_interval_eq {start len piece : ℕ} (hEnd : start + len ≤ 66560)
    (hFirst : refinedCubicPieceIndex (start + 1) = piece)
    (hLast : refinedCubicPieceIndex (start + len) = piece) :
    refinedPackInterval start len = refinedCubicLoopPiece start len piece :=
  ((refined_cubic_loop_eq start len piece).trans
      (refined_pack_cubic_piece_eq hEnd hFirst hLast)).symm

end PseudoPrime.PrimeTestBounds.MillerRabin
