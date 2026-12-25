/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortArithmetic
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortPhaseFields
public import Mathlib.Algebra.Order.Ring.Int

/-! # Fixed-point endpoint sums and the integer sign test -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Decode a sum of k encoded pairs by subtracting k offsets. -/
def shortUnpack (u k : ℕ) : ℤ × ℤ :=
  ((u % 2 ^ 64 : ℕ) - (k * 2 ^ 50 : ℤ), (u >>> 64 : ℕ) - (k * 2 ^ 50 : ℤ))

/-- The two fixed amplitudes share the real component and opposite imaginary components. -/
def shortRotCode (v : ℕ) (right : Bool) : ℕ :=
  let a := v % 2 ^ 48
  let b := (v >>> 48) % 2 ^ 48
  shortPack (2 ^ 50 + a) (if right then 2 ^ 50 - b else 2 ^ 50 + b)

/-- Multiply two encoded endpoint pairs using only primitive natural operations.
Reuse the two bias corrections in both coordinates, keeping the half-unit before each shift. -/
def shortWordMul (u v : ℕ) : ℕ :=
  let a := Nat.mod u (2 ^ 64)
  let b := Nat.shiftRight u 64
  let c := Nat.mod v (2 ^ 64)
  let d := Nat.shiftRight v 64
  let p := Nat.mul (2 ^ 50) (Nat.add a c)
  let q := Nat.mul (2 ^ 50) (Nat.add b d)
  let x :=
    Nat.shiftRight
      (Nat.sub (Nat.add (Nat.add (Nat.mul a c) q) (2 ^ 98 + 2 ^ 47)) (Nat.add (Nat.mul b d) p)) 48
  let y :=
    Nat.shiftRight
      (Nat.sub (Nat.add (Nat.add (Nat.mul a d) (Nat.mul b c)) (2 ^ 101 + 2 ^ 98 + 2 ^ 47))
        (Nat.add p q))
      48
  Nat.add x (Nat.mul (2 ^ 64) y)

/-- Extract the 128-bit slot at index i of the archive u by shifting and masking.
Only the lower half of the archive is needed for the later endpoint terms. -/
def shortWordSlot (u i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight u (Nat.mul 128 i)) (2 ^ 128 - 1)

/-- Compute the next encoded power from field v and archive u at center m.
Split fields reuse two factors. Direct fields use the signed choice of the rotation. -/
def shortWordNext (m : ℕ) (right : Bool) (v u : ℕ) : ℕ :=
  bif Nat.beq v 0 then shortPack (2 ^ 50 + 2 ^ 48) (2 ^ 50)
  else
    bif Nat.ble v (2 ^ 22 - 1) then
      shortWordMul (shortWordSlot u (Nat.mod v 2048)) (shortWordSlot u (Nat.div v 2048))
    else
      shortWordMul (shortCenterCode (Nat.div (Nat.mul m (Nat.shiftRight v 96)) (10 ^ 9)))
        (shortRotCode v right)

/-- Return the archive and sum through the supplied index for one side of m.
The kernel uses primitive additions and shifts when extending the stored prefix. -/
def shortWordPrefix (field : ℕ → ℕ) (m : ℕ) (right : Bool) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let prev := shortWordPrefix field m right k
    let y := shortWordNext m right (field (Nat.succ k)) prev.1
    (Nat.add prev.1 (Nat.shiftLeft y (Nat.mul 128 (Nat.succ k))), Nat.add prev.2 y)

/-- Sum k packed powers after start for the specified field, center and side.
All lookups use the fixed archive u, so no high slots are built while summing. -/
def shortWordSum (field : ℕ → ℕ) (m : ℕ) (right : Bool) (u start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    Nat.add (shortWordSum field m right u start k)
      (shortWordNext m right (field (Nat.succ (Nat.add start k))) u)

/-- Compute the integer endpoint at t with scale 2^48, cutoff N and center m.
Store the first half of the powers, sum the rest through N − 1 and correct the last separately. -/
def shortHalfValue (field : ℕ → ℕ) (m N : ℕ) (right : Bool) (t : ℤ) : ℤ × ℤ :=
  let d := N / 2
  let p := shortWordPrefix field m right d
  let z := p.2 + shortWordSum field m right p.1 d (N - 1 - d)
  let last := shortUnpack (shortWordNext m right (field N) p.1) 1
  shortMul (shortPartCoefficient t N) last + shortUnpack z (N - 1)

/-- Numerator of the endpoint dot bound on integer pairs p and q at scale 2^48.
Multiply the rational expression with error 1801/10^11 by (2^48 * 10^11)^2.
The sign of this integer is the final acceptance test for each pair of endpoints. -/
def shortDotBound (p q : ℤ × ℤ) : ℤ :=
  let a : ℤ := 1801 * 2 ^ 48
  let b : ℤ := 10 ^ 11
  let r := |p.1| + |q.1| + |p.2| + |q.2|
  (p.1 * q.1 + p.2 * q.2) * b ^ 2 + a * (r * b + 2 * a)

/-- Check the center m in billionths, the cutoff N and the two endpoints.
The same packed fields supply both sums. A strictly negative integer bound
certifies the rational comparison used in the zero proof. -/
def shortHalfRow (field : ℕ → ℕ) (m N : ℕ) : Bool :=
  decide
      (128 ≤ N ∧
        N ≤ 1600 ∧ 14 * 10 ^ 9 ≤ m ∧ m ≤ 5999 * 10 ^ 9 ∧ m + 65 * 10 ^ 9 ≤ 4 * N * 10 ^ 9) &&
    decide
      (shortDotBound (shortHalfValue field m N false ((m : ℤ) - 1000))
          (shortHalfValue field m N true ((m : ℤ) + 1000)) <
        0)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
