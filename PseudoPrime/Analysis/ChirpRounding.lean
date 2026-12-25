/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Int.Basic

/-! # Signed rounding and natural differences for transform and endpoint checks -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Nearest integer to x divided by 2b for b positive. Euclidean division
breaks ties toward positive infinity, even when x is negative. -/
def chirpRound (x b : ℤ) : ℤ :=
  (x + b) / (2 * b)

/-- Interpret a pair of naturals as their signed difference.
The two components need not be disjoint, even after a rounded Horner step. -/
def chirpNet (a : ℕ × ℕ) : ℤ :=
  (a.1 : ℤ) - a.2

/-- Add two differences componentwise, keeping their unsigned representation.
The projection and the fallback both use this operation before decoding. -/
def chirpAddParts (a b : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.add a.1 b.1, Nat.add a.2 b.2)

/-- Multiply the difference a by a signed weight x. For a negative weight,
exchange the components and use the positive magnitude in the two natural products. -/
def chirpScaleParts (a : ℕ × ℕ) (x : ℤ) : ℕ × ℕ :=
  match x with
  | .ofNat m => (Nat.mul a.1 m, Nat.mul a.2 m)
  | .negSucc n => (Nat.mul a.2 (Nat.succ n), Nat.mul a.1 (Nat.succ n))

/-- Round the difference a with denominator 2b into its positive and negative
parts. Offsets b and b − 1 implement ties toward positive infinity on both sides. -/
def chirpRoundParts (a : ℕ × ℕ) (b : ℕ) : ℕ × ℕ :=
  (Nat.div (Nat.sub (Nat.add a.1 b) a.2) (Nat.mul 2 b),
    Nat.div (Nat.sub (Nat.add a.2 (Nat.sub b 1)) a.1) (Nat.mul 2 b))

end PseudoPrime.Analysis
