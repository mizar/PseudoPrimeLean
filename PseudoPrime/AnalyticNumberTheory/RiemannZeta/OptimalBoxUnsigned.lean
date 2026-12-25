/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBoxPhase

/-! # Unsigned evaluation of the endpoint phases -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Split each signed Taylor numerator into its positive and negative
parts by grouping exponents modulo four. The first pair encodes the real part
and the second pair the imaginary part for the negative phase. -/
def boxParts (x : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let u := x * x
  let v := u * u
  let a :=
    boxNatWeight 0 +
      v * (boxNatWeight 4 + v * (boxNatWeight 8 + v * (boxNatWeight 12 + v * boxNatWeight 16)))
  let b :=
    boxNatWeight 2 +
      v * (boxNatWeight 6 + v * (boxNatWeight 10 + v * (boxNatWeight 14 + v * boxNatWeight 18)))
  let c :=
    boxNatWeight 3 +
      v * (boxNatWeight 7 + v * (boxNatWeight 11 + v * (boxNatWeight 15 + v * boxNatWeight 19)))
  let d :=
    boxNatWeight 1 +
      v * (boxNatWeight 5 + v * (boxNatWeight 9 + v * (boxNatWeight 13 + v * boxNatWeight 17)))
  ((a, u * b), (x * u * c, x * d))

/-- Shift both coordinates by twice the scale before rescaling. A zero
coordinate marks any possible saturation in natural subtraction. -/
def boxStart (x : ℕ) : ℕ × ℕ :=
  let b := boxNatWeight 0
  let p := boxParts x
  ((2 * b + p.1.1 - p.1.2) * 10 ^ 21 / b, (2 * b + p.2.1 - p.2.2) * 10 ^ 21 / b)

/-- Shifted square with an absorbing failure flag. -/
def boxStep (p : ℕ × ℕ) : ℕ × ℕ :=
  let g := 10 ^ 21
  let x := p.1
  let y := p.2
  if x * y == 0 then (0, 0)
  else
    ((x * x + 4 * g * y + 2 * g * g - (y * y + 4 * g * x)) / g,
      (2 * x * y + 10 * g * g - 4 * g * (x + y)) / g)

/-- Apply the required number of rounded squares. -/
def boxSteps (p : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => p
  | k + 1 => boxStep (boxSteps p k)

/-- Decode the offset result when all digits are positive, reverting
to the integer specification when a digit might have been clipped. -/
def boxPhaseNat (m x : ℕ) : ℤ × ℤ :=
  let y := boxSteps (boxStart (x * 2 ^ (17 - m))) m
  if y.1 * y.2 == 0 then boxPhaseGrid m x else ((y.1 : ℤ) - 2 * 10 ^ 21, (y.2 : ℤ) - 2 * 10 ^ 21)

/-- Subtract the common offset from a pair of natural coordinates. -/
def boxDecode (p : ℕ × ℕ) : ℤ × ℤ :=
  ((p.1 : ℤ) - 2 * 10 ^ 21, (p.2 : ℤ) - 2 * 10 ^ 21)

/-- A positive quotient rules out truncation of the subtraction. Removing
the offset from the quotient is exact for Euclidean division. -/
private theorem offset_div {a b d : ℕ} {z : ℤ} (hd : (d : ℤ) ≠ 0) (hp : 0 < (a - b) / d)
    (he : (a : ℤ) - b = z + d * (2 * 10 ^ 21 : ℤ)) :
    (((a - b) / d : ℕ) : ℤ) - 2 * 10 ^ 21 = z / d := by
  have ht := Nat.sub_pos_iff_lt.mp (hp.trans_le (Nat.div_le_self _ _))
  rw [Int.natCast_ediv, Int.natCast_sub ht.le, he, Int.add_mul_ediv_left _ _ hd,
    add_sub_cancel_right]

/-- A successful unsigned square decodes to the exact signed square.
The flag also shows that neither input coordinate was clipped. -/
private theorem box_step_correct (p : ℕ × ℕ) (h : 0 < (boxStep p).1 * (boxStep p).2) :
    0 < p.1 * p.2 ∧ boxDecode (boxStep p) = Analysis.gridSquare (10 ^ 21) (boxDecode p) := by
  have hp : p.1 * p.2 ≠ 0 := by
    intro he
    simp only [boxStep, he, beq_self_eq_true, ite_true, Nat.mul_zero, lt_self_iff_false] at h
  refine ⟨Nat.pos_of_ne_zero hp, ?_⟩
  simp only [boxStep, beq_iff_eq, ite_eq_right hp, Analysis.gridSquare, boxDecode] at h ⊢
  apply Prod.ext
  · apply offset_div (by decide) (Nat.pos_of_mul_pos_right h)
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Nat.cast_ofNat]
    ring
  · apply offset_div (by decide) (Nat.pos_of_mul_pos_left h)
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Nat.cast_ofNat]
    ring

/-- Regrouping the signed Horner polynomials by exponent modulo four
recovers both original numerators for a nonnegative input. -/
private theorem box_parts_eq (x : ℕ) :
    boxNumerators x =
      ((↑(boxParts x).1.1 : ℤ) - (boxParts x).1.2, (↑(boxParts x).2.1 : ℤ) - (boxParts x).2.2) := by
  have he (j : ℕ) : boxPhaseWeight j = ↑(boxNatWeight j) := rfl
  apply Prod.ext <;> simp only [boxNumerators, boxParts, he, Int.natCast_add, Int.natCast_mul] <;>
    ring

/-- The initial Taylor division uses the same offset identity as a square,
after distributing the scale across the natural subtraction. -/
private theorem box_start_div {a b : ℕ}
    (h : 0 < (2 * boxNatWeight 0 + a - b) * 10 ^ 21 / boxNatWeight 0) :
    (((2 * boxNatWeight 0 + a - b) * 10 ^ 21 / boxNatWeight 0 : ℕ) : ℤ) - 2 * 10 ^ 21 =
      ((a : ℤ) - b) * ↑(10 ^ 21 : ℕ) / ↑(boxNatWeight 0) := by
  rw [Nat.sub_mul] at h ⊢
  apply offset_div (by decide) h
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow, Nat.cast_ofNat]
  ring

/-- Positivity of the initial digits proves exact agreement with the
integer Taylor evaluator, including the floor on the negative coordinate. -/
private theorem box_start_correct (x : ℕ) (h : 0 < (boxStart x).1 * (boxStart x).2) :
    boxDecode (boxStart x) = Analysis.gridRescale (boxNatWeight 0) (10 ^ 21) (boxNumerators x) := by
  rw [box_parts_eq]
  exact
    Prod.ext (box_start_div (Nat.pos_of_mul_pos_right h))
      (box_start_div (Nat.pos_of_mul_pos_left h))

/-- The absorbing flag propagates failure, so a final positive product
certifies the entire sequence of rounded squares by induction. -/
private theorem box_steps_correct (x m : ℕ)
    (h : 0 < (boxSteps (boxStart x) m).1 * (boxSteps (boxStart x) m).2) :
    boxDecode (boxSteps (boxStart x) m) =
      Analysis.gridSquares (10 ^ 21)
        (Analysis.gridRescale (boxNatWeight 0) (10 ^ 21) (boxNumerators x)) m := by
  induction m with
  | zero => exact box_start_correct x h
  | succ m ih =>
    obtain ⟨hp, he⟩ := box_step_correct (boxSteps (boxStart x) m) h
    rw [boxSteps, Analysis.gridSquares, he, ih hp]

/-- The unsigned evaluator returns exactly the original integer phase
for every input and depth, using the signed fallback on a zero digit. -/
theorem box_phase_nat_eq (m x : ℕ) : boxPhaseNat m x = boxPhaseGrid m x := by
  dsimp only [boxPhaseNat]
  split
  · rfl
  next h => exact box_steps_correct (x * 2 ^ (17 - m)) m (Nat.pos_of_ne_zero (mt beq_iff_eq.mpr h))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
