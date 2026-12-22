/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrianglePacked
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrianglePacked

/-! # Integer proposals for simultaneous sine checks -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Untrusted proposal parameters for one column: a complex rotation,
an amplitude and a cosine coefficient. The checker verifies the output
independently of the method of generating these numbers. -/
abbrev SineParams :=
  (ℤ × ℤ) × ℕ × ℕ

/-- Generate the upper half of a block by a fixed-point rotation.
The mask removes the low multiplication residues in each digit. -/
def tiltPack (n : ℕ) (c s : ℤ) (x y : ℕ) : ℕ :=
  let d : ℤ := sineUnit
  let v := c * x + s * y + d * (d - c - s) * (Analysis.meshOnes n : ℤ)
  (v.toNat >>> 96) &&& ((2 * sineUnit - 1) * Analysis.meshOnes n)

/-- Fixed-point complex product for the proposal only. -/
def tiltMul (u v : ℤ × ℤ) : ℤ × ℤ :=
  ((u.1 * v.1 - u.2 * v.2) / sineUnit, (u.1 * v.2 + u.2 * v.1) / sineUnit)

/-- Repeated squaring gives the rotation by a power-of-two distance. -/
def tiltDyadic (z : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => z
  | k + 1 =>
    let t := tiltDyadic z k
    tiltMul t t

/-- Compute the proposed initial phase of block m by binary powering. -/
def tiltPower (z : ℤ × ℤ) (m : ℕ) : ℕ → ℤ × ℤ
  | 0 => (sineUnit, 0)
  | k + 1 =>
    let v := tiltPower z m k
    if m.testBit k then tiltMul v (tiltDyadic z k) else v

/-- Build both coordinate blocks by successive doubling. Only the
imaginary coordinate is used in the final check. -/
def tiltBlock (z w : ℤ × ℤ) : ℕ → ℕ × ℕ
  | 0 => ((sineUnit + w.1).toNat, (sineUnit + w.2).toNat)
  | k + 1 =>
    let p := tiltBlock z w k
    let u := tiltDyadic z k
    let n := 2 ^ k
    (p.1 + (tiltPack n u.1 (-u.2) p.1 p.2 <<< (200 * n)),
      p.2 + (tiltPack n u.2 u.1 p.1 p.2 <<< (200 * n)))

/-- A checked initial digit differs from the certified decimal
starting value by at most 10⁻²³. -/
private theorem path_initial_close {x : ℕ} {a : ℤ}
    (h : |((x : ℤ) - (sineUnit : ℤ)) * 10 ^ 24 - a * (sineUnit : ℤ)| ≤ 10 * (sineUnit : ℤ)) :
    |(x : ℝ) / (sineUnit : ℝ) - 1 - (a : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 23 := by
  have ht := (Int.cast_le (R := ℝ)).mpr h
  simp only [Int.cast_abs, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow,
    Int.cast_ofNat, sineUnit, Nat.cast_pow, Nat.cast_ofNat] at ht
  simp only [sineUnit, Nat.cast_pow, Nat.cast_ofNat]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ht).1, (abs_le.mp ht).2]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
