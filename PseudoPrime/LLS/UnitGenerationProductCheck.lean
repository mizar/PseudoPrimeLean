/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.UnitGenerationProductMask
public import Mathlib.Data.ZMod.Basic

/-! # Residue-ring interpretation of finite LLS products

The mask checker uses natural arithmetic. Only proofs relating the mask to unit generation
need the residue ring. Keep the finite certificate blocks independent of that import.
-/

@[expose] public section

namespace PseudoPrime.LLS

/-- Evaluate a mixed-radix product in the residue ring.
Input: a modulus, generator/radix rows and a natural index, without validity assumptions.
Output: the product obtained by successive quotient and remainder digits.
Role: enumerate candidate residues for an independently checked coverage mask. -/
def unitGenerationProductValue (q : ℕ) : List (ℕ × ℕ) → ℕ → ZMod q
  | [], _ => 1
  | (p, d) :: rows, i => unitGenerationProductValue q rows (i / d) * (p : ZMod q) ^ (i % d)

end PseudoPrime.LLS
