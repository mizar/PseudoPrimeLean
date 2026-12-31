/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ScaledRationalPhase

/-! # Exact integer evaluation of rounded complex squares -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Divide both integer coordinates by the common denominator G.
This embeds a fixed-point value into the rational phase evaluator. -/
def gridPair (G : ℕ) (p : ℤ × ℤ) : ℚ × ℚ :=
  (p.1 / (G : ℚ), p.2 / (G : ℚ))

/-- Square an integer pair on grid G, rounding both coordinates down
by Euclidean division. This is one range-doubling step. -/
def gridSquare (G : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  ((p.1 * p.1 - p.2 * p.2) / G, (2 * p.1 * p.2) / G)

/-- Starting with p on grid G, perform k fixed-point squares to recover
the full phase from its range-reduced Taylor approximation. -/
def gridSquares (G : ℕ) (p : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => p
  | k + 1 => gridSquare G (gridSquares G p k)

/-- Clearing a positive grid denominator before taking floors identifies
the integer square with the rational rounded square. -/
theorem grid_square_eq {G : ℕ} (hG : 0 < G) (p : ℤ × ℤ) :
    gridPair G (gridSquare G p) = rationalRoundedSquare G (gridPair G p) := by
  have hg : (G : ℚ) ≠ 0 := (Nat.cast_pos.mpr hG).ne'
  apply Prod.ext <;>
    simp only [gridPair, gridSquare, rationalRoundedSquare, rationalComplexRound,
      rationalComplexMul, rationalGridFloor, ← Rat.floor_intCast_div_natCast, Int.cast_sub,
      Int.cast_mul, Int.cast_ofNat] <;>
    congr 3 <;>
    simp only [div_mul_div_comm, ← sub_div, ← add_div, ← div_div, div_mul_cancel₀ _ hg]
  ring

/-- Induction transfers every rounded square on a positive grid,
so the integer computation preserves the rational phase exactly. -/
theorem grid_squares_eq {G : ℕ} (hG : 0 < G) (p : ℤ × ℤ) (k : ℕ) :
    gridPair G (gridSquares G p k) = rationalRoundedSquareIter G (gridPair G p) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gridSquares, grid_square_eq hG, ih, rationalRoundedSquareIter]

/-- Rescale the numerator p from denominator d to grid G by rounding down.
The signed quotients account for negative imaginary parts. -/
def gridRescale (d G : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * G / d, p.2 * G / d)

/-- The floor formula for rational division identifies the two signed
quotients with the coordinatewise grid rounding used before squaring. -/
theorem grid_rescale_eq (d G : ℕ) (p : ℤ × ℤ) :
    gridPair G (gridRescale d G p) = rationalComplexRound G (gridPair d p) := by
  simp only [gridPair, gridRescale, rationalComplexRound, rationalGridFloor,
    ← Rat.floor_intCast_div_natCast, Int.cast_mul, Int.cast_natCast, div_mul_eq_mul_div]

end PseudoPrime.Analysis
