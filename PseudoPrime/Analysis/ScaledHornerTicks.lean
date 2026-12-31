/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.RationalHorner16Correct
public import PseudoPrime.Analysis.GridSquares

/-! # Integer Horner evaluation before repeated grid rounding -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For a complex argument with numerators `z` and positive denominator `d`,
evaluate `k` Horner steps starting at offset `j`. Each step clears the factor
`(j + 1) * d` for both coordinates. The result records their common denominator. -/
def hornerTicks (z : ℤ × ℤ) (d : ℕ) : ℕ → ℕ → ℕ × (ℤ × ℤ)
  | 0, _ => (1, 1, 0)
  | k + 1, j =>
    let t := hornerTicks z d k (j + 1)
    let b := (j + 1) * (d * t.1)
    (b, (b : ℤ) + (z.1 * t.2.1 - z.2 * t.2.2), z.1 * t.2.2 + z.2 * t.2.1)

/-- A positive input denominator stays positive at every offset because
each Horner step multiplies it only by positive factors. -/
private theorem horner_ticks_pos (z : ℤ × ℤ) {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    0 < (hornerTicks z d k j).1 := by
  induction k generalizing j with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos j) (Nat.mul_pos hd (ih (j + 1)))

/-- For positive denominators the cleared real coordinate adds one and
the imaginary coordinate only scales the product. This is the rational Horner step. -/
private theorem horner_ticks_step (z w : ℤ × ℤ) {d a : ℕ} (hd : 0 < d) (ha : 0 < a) (j : ℕ) :
    let b := (j + 1) * (d * a)
    gridPair b (b + (z.1 * w.1 - z.2 * w.2), z.1 * w.2 + z.2 * w.1) =
      rationalComplexAdd (1, 0)
        (rationalComplexScale (1 / (j + 1 : ℚ))
          (rationalComplexMul (gridPair d z) (gridPair a w))) := by
  intro b
  have hb : (b : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.succ_pos j) (Nat.mul_pos hd ha)).ne'
  simp only [gridPair, rationalComplexAdd, rationalComplexScale, rationalComplexMul, Int.cast_add,
    Int.cast_natCast, Int.cast_sub, Int.cast_mul, div_mul_div_comm, ← sub_div, ← add_div, one_mul,
    zero_add]
  rw [add_div, div_self hb]
  simp only [b, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- At all offsets, dividing once by the accumulated denominator recovers
the exact rational pair. Induction uses the common-denominator step. -/
private theorem horner_ticks_eq (z : ℤ × ℤ) {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    gridPair (hornerTicks z d k j).1 (hornerTicks z d k j).2 =
      rationalExpHorner (gridPair d z) k j := by
  induction k generalizing j with
  | zero =>
    simp only [hornerTicks, gridPair, rationalExpHorner, Int.cast_one, Int.cast_zero, Nat.cast_one,
      div_one]
  | succ k ih =>
    rw [rationalExpHorner, ← ih]
    exact horner_ticks_step z _ hd (horner_ticks_pos z hd k (j + 1)) j

/-- Round a degree-`n` exponential polynomial at `z/d` to grid `G`,
then perform `k` squares on that grid. Only the result needs rational coordinates. -/
def roundedHornerTicks (G : ℕ) (z : ℤ × ℤ) (d n k : ℕ) : ℚ × ℚ :=
  let t := hornerTicks z d n 0
  gridPair G (gridSquares G (gridRescale t.1 G t.2) k)

/-- For positive denominators and grid, each signed division implements the
corresponding rational floor. Apply the initial rounding and all squares in order. -/
private theorem rounded_horner_ticks_eq {G : ℕ} (hG : 0 < G) (z : ℤ × ℤ) {d : ℕ} (hd : 0 < d)
    (n k : ℕ) :
    roundedHornerTicks G z d n k =
      rationalRoundedSquareIter G (rationalComplexRound G (rationalExpHorner (gridPair d z) n 0))
        k := by
  simp only [roundedHornerTicks, grid_squares_eq hG, grid_rescale_eq, horner_ticks_eq z hd]

/-- Evaluate the degree-`n` phase on a positive grid. Reduce `v` by `2^k`,
take the imaginary argument, and recover the phase by `k` rounded squares. -/
def tickPhase (G : ℕ) (v : ℚ) (n k : ℕ) : ℚ × ℚ :=
  let r := v / 2 ^ k
  roundedHornerTicks G (0, r.num) r.den n k

/-- For every phase and positive grid the signed ticks preserve exactly the
rational Taylor sum through degree `n`, including the floors before and after each square. -/
theorem tick_phase_eq {G : ℕ} (hG : 0 < G) (v : ℚ) (n k : ℕ) :
    tickPhase G v n k = rationalScaledPhase G v (n + 1) k := by
  let r := v / 2 ^ k
  rw [tickPhase, rationalScaledPhase, ← rational_horner_phase_poly]
  simpa only [gridPair, Int.cast_zero, zero_div, Rat.num_div_den] using
    rounded_horner_ticks_eq hG (0, r.num) r.den_pos n k

/-- Evaluate a real exponential on a positive grid by using a real reduced
argument in the same integer recurrence as for the phase. -/
def tickRealExp16 (G : ℕ) (v : ℚ) (k : ℕ) : ℚ × ℚ :=
  let r := v / 2 ^ k
  roundedHornerTicks G (r.num, 0) r.den 15 k

/-- For every real input and positive grid the signed ticks recover the
rational Horner value. This checks the stored low-zero amplitudes exactly. -/
theorem tick_real_exp_eq {G : ℕ} (hG : 0 < G) (v : ℚ) (k : ℕ) :
    tickRealExp16 G v k = rationalHornerRealExp16 G v k := by
  let r := v / 2 ^ k
  rw [tickRealExp16, rationalHornerRealExp16]
  simpa only [gridPair, Int.cast_zero, zero_div, Rat.num_div_den] using
    rounded_horner_ticks_eq hG (r.num, 0) r.den_pos 15 k

end PseudoPrime.Analysis
