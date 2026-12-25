/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBoxWeights
public import Mathlib.Data.Int.Basic

/-! # Packed quarter turns for endpoint phases -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- One quarter of the lower decimal period, in units of 10^(-24). -/
def quarterUnit : ℕ :=
  1570796326794896619230000

/-- Encode two unsigned components in adjacent 64-bit fields. The
second component is unbounded until a range proof is applied. -/
def shortPack (x y : ℕ) : ℕ :=
  x + 2 ^ 64 * y

/-- Evaluate terms with indices j, j+4, …, j+16 by Horner's rule at x.
The four calls below use the fourth power of the scaled argument and the original weights. -/
def shortTaylorGroup (x j : ℕ) : ℕ :=
  Nat.add (boxNatWeight j)
    (Nat.mul x
      (Nat.add (boxNatWeight (Nat.add j 4))
        (Nat.mul x
          (Nat.add (boxNatWeight (Nat.add j 8))
            (Nat.mul x
              (Nat.add (boxNatWeight (Nat.add j 12)) (Nat.mul x (boxNatWeight (Nat.add j 16)))))))))

/-- Return both biased Taylor coordinates for the absolute angle a with no squaring.
Use primitive natural operations in the kernel's repeated endpoint calculations. -/
def shortTaylorStart (a : ℕ) : ℕ × ℕ :=
  let x := Nat.mul a (2 ^ 17)
  let u := Nat.mul x x
  let v := Nat.mul u u
  let b := boxNatWeight 0
  (Nat.div
      (Nat.mul (Nat.sub (Nat.add (2 * b) (shortTaylorGroup v 0)) (Nat.mul u (shortTaylorGroup v 2)))
        (10 ^ 21))
      b,
    Nat.div
      (Nat.mul
        (Nat.sub (Nat.add (2 * b) (Nat.mul (Nat.mul x u) (shortTaylorGroup v 3)))
          (Nat.mul x (shortTaylorGroup v 1)))
        (10 ^ 21))
      b)

/-- Convert the biased decimal coordinate n to its rounded binary field.
The numerator incorporates both the input bias and the final positive offset. -/
def shortPositiveField (n : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul n (2 ^ 48)) (2 ^ 49 * 10 ^ 21 + 5 * 10 ^ 20)) (10 ^ 21)

/-- Encode the negative of the coordinate represented by n, rounding after negation.
Truncated subtraction implements the nonnegative part of the signed result. -/
def shortNegativeField (n : ℕ) : ℕ :=
  Nat.div (Nat.sub (6 * 2 ^ 48 * 10 ^ 21 + 5 * 10 ^ 20) (Nat.mul n (2 ^ 48))) (10 ^ 21)

/-- Select two of the four pre-rounded signed fields for q clockwise quarter turns.
The arguments x, nx, y and ny encode the two coordinates and their negatives. -/
def shortTurnFields (q x nx y ny : ℕ) : ℕ :=
  let k := Nat.mod q 4
  bif Nat.beq k 0 then shortPack x y
  else
    bif Nat.beq k 1 then shortPack y nx
    else bif Nat.beq k 2 then shortPack nx ny else shortPack ny x

/-- Pack the biased pair p for a remainder of sign pos and q quarter turns.
Conjugation exchanges the two imaginary fields before the turn. -/
def shortPackStart (q : ℕ) (pos : Bool) (p : ℕ × ℕ) : ℕ :=
  let y := bif pos then shortPositiveField p.2 else shortNegativeField p.2
  let ny := bif pos then shortNegativeField p.2 else shortPositiveField p.2
  shortTurnFields q (shortPositiveField p.1) (shortNegativeField p.1) y ny

/-- Evaluate a reduced angle with magnitude a and sign pos before q quarter turns.
The Taylor fields are strictly positive on 0 ≤ a ≤ quarterUnit / 2, the range
supplied by the remainder calculation. -/
def shortPhaseAt (q : ℕ) (pos : Bool) (a : ℕ) : ℕ :=
  shortPackStart q pos (shortTaylorStart a)

/-- Evaluate the offset remainder r and then apply q quarter turns.
The upper half includes zero, as in the reference reduction. -/
def shortRemainderCode (q r : ℕ) : ℕ :=
  if quarterUnit / 2 ≤ r then shortPhaseAt q true (r - quarterUnit / 2)
  else shortPhaseAt q false (quarterUnit / 2 - r)

/-- Encode the center phase for a nonnegative angle a in the endpoint grid.
Use the nearest quarter turn so that only the small remainder enters the Taylor sum. -/
def shortCenterCode (a : ℕ) : ℕ :=
  let y := a + quarterUnit / 2
  shortRemainderCode (y / quarterUnit) (y % quarterUnit)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
