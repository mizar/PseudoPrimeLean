/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public meta import Lean
public meta import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Candidate digits for the refined spline convolution -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Evaluate the shifted spline digits in order, advancing the rounded decay once
per sample. The result is candidate data used only to construct the packed word. -/
private meta def computedDigits : Array Nat :=
  Id.run do
    let mut digits := #[]
    for i in [:66560] do
      digits := digits.push (refinedCubicSample (i + 1) + 2_000_000_000_000_000).toNat
    let mut height := refinedBridgeSample
    for _ in [:222719] do
      digits := digits.push (height + 2_000_000_000_000_000).toNat
      height := refinedDecaySample height
    return digits

/-- Pack the candidate digits in `[lo, hi)` into a balanced integer expression.
Each leaf contains at most 128 digits in base `2 ^ 128`. -/
private meta partial def packedExpr (digits : Array Nat) (lo hi : Nat) : Lean.Expr :=
  if hi - lo ≤ 128 then
    let packed :=
      ((List.range (hi - lo)).reverse).foldl (fun acc j ↦ digits[lo + j]! + (acc <<< 128)) 0
    Lean.mkNatLit packed
  else
    let mid := (lo + hi) / 2
    Lean.mkApp2 (Lean.mkConst ``Nat.add) (packedExpr digits lo mid)
      (Lean.mkApp2 (Lean.mkConst ``Nat.shiftLeft) (packedExpr digits mid hi)
        (Lean.mkNatLit (128 * (mid - lo))))

local elab "refinedComputedInput%" : term =>
  let digits := computedDigits
  return packedExpr digits 0 digits.size

/-- The candidate word containing all 289,279 shifted interior spline samples.
The input certificate checks this expression against the spline in the kernel. -/
private noncomputable def computedSampleWord : Nat :=
  refinedComputedInput%

end PseudoPrime.PrimeTestBounds.MillerRabin
