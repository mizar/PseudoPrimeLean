/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ChirpRounding
public import Mathlib.Algebra.Group.Prod

/-! # Integer corrections for both endpoints of a zero interval -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Multiply signed pairs at scale 2^48 and round each coordinate once. -/
def shortMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (Analysis.chirpRound (x.1 * y.1 - x.2 * y.2) (2 ^ 47),
    Analysis.chirpRound (x.1 * y.2 + x.2 * y.1) (2 ^ 47))

/-- Round a signed numerator divided by a positive denominator to
48 fractional bits. Multiplying both by two allows odd denominators. -/
def shortFraction (a d : ℤ) : ℤ :=
  Analysis.chirpRound (a * 2 ^ 49) d

/-- The two coordinates of (s+k)/(4N) when the height is t billionths. -/
def shortRatio (t : ℤ) (N k : ℕ) : ℤ × ℤ :=
  (shortFraction (2 * (k : ℤ) + 1) (8 * N), shortFraction t (4 * N * 10 ^ 9))

/-- The squared pole denominator scaled by four times 10^18. -/
def shortDen (t : ℤ) : ℤ :=
  10 ^ 18 + 4 * t ^ 2

/-- Round the pole and the half endpoint together. Both coordinates
use the same squared denominator before the real half is added. -/
def shortPole (t : ℤ) (N : ℕ) : ℤ × ℤ :=
  let d := shortDen t
  (shortFraction (d - 4 * N * 10 ^ 18) (2 * d), shortFraction (-(4 * N * t * 10 ^ 9)) d)

/-- Rounded real weights at scale 2^48 in order of increasing even
Bernoulli index. The same 32 values serve all endpoint checks. -/
def shortWeight (j : ℕ) : ℤ × ℤ :=
  (([93824992236885, -25019997929836, 9531427782795, -3812571113118, 1540432772977, -623847060001,
            252788967873, -102446800762, 41519648435, -16827231513, 6819815178, -2763966490,
            1120193375, -453997270, 183998162, -74571646, 30222750, -12248819, 4964259, -2011939,
            815408, -330472, 133935, -54282, 22000, -8916, 3614, -1465, 594, -241, 97, -40] :
          List ℤ).getD
      j 0,
    0)

/-- Store each of two signed coordinates as the difference of two natural numbers.
The product and accumulated correction can both be updated in this representation. -/
abbrev ShortParts :=
  (ℕ × ℕ) × (ℕ × ℕ)

/-- Recover both signed coordinates, including their original fixed-point scale.
No disjointness condition on the supplied parts is needed. -/
def shortPartValue (x : ShortParts) : ℤ × ℤ :=
  (Analysis.chirpNet x.1, Analysis.chirpNet x.2)

/-- Add x and y independently in each of their four fields. This keeps the
running sum in natural numbers until the final correction is decoded. -/
def shortPartAdd (x y : ShortParts) : ShortParts :=
  (Analysis.chirpAddParts x.1 y.1, Analysis.chirpAddParts x.2 y.2)

/-- Multiply x by the signed pair y at scale 2^48. Real and imaginary parts
each undergo a single division, with ties rounded toward positive infinity. -/
def shortPartMul (x : ShortParts) (y : ℤ × ℤ) : ShortParts :=
  (Analysis.chirpRoundParts
      (Analysis.chirpAddParts (Analysis.chirpScaleParts x.1 y.1)
        (Analysis.chirpScaleParts x.2 (-y.2)))
      (2 ^ 47),
    Analysis.chirpRoundParts
      (Analysis.chirpAddParts (Analysis.chirpScaleParts x.1 y.2) (Analysis.chirpScaleParts x.2 y.1))
      (2 ^ 47))

/-- Multiply x by the j-th real weight. Its imaginary coordinate vanishes,
so the two coordinates can be scaled and rounded independently. -/
def shortPartWeight (x : ShortParts) (j : ℕ) : ShortParts :=
  let r := (shortWeight j).1
  (Analysis.chirpRoundParts (Analysis.chirpScaleParts x.1 r) (2 ^ 47),
    Analysis.chirpRoundParts (Analysis.chirpScaleParts x.2 r) (2 ^ 47))

/-- Start at the unit product and the pole of t at cutoff N. Each iteration
uses two ratios, adding the odd product times its real Bernoulli weight to the sum. -/
def shortPartScan (t : ℤ) (N : ℕ) : ℕ → ShortParts × ShortParts
  | 0 =>
    let z := shortPole t N
    (((2 ^ 48, 0), (0, 0)), ((z.1.toNat, (-z.1).toNat), (z.2.toNat, (-z.2).toNat)))
  | j + 1 =>
    let p := shortPartScan t N j
    let odd := shortPartMul p.1 (shortRatio t N (2 * j))
    (shortPartMul odd (shortRatio t N (2 * j + 1)), shortPartAdd p.2 (shortPartWeight odd j))

/-- Compute the coefficient at t and N with natural products and sums.
After 31 steps use the last odd product and recover the signed pair. -/
def shortPartCoefficient (t : ℤ) (N : ℕ) : ℤ × ℤ :=
  let p := shortPartScan t N 31
  let odd := shortPartMul p.1 (shortRatio t N 62)
  shortPartValue (shortPartAdd p.2 (shortPartWeight odd 31))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
