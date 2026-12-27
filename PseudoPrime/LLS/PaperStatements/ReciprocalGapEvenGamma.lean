/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! # Certified parity savings for reciprocal-gap Gamma inputs -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- At a nonzero original level, the primitive character of an even character is even.
Transfer the value at minus one, which is coprime to every level.
This preserves the parity saving after primitive normalization. -/
theorem reciprocalGap_primitiveCharacter_even {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (he : χ.Even) : χ.primitiveCharacter.Even := by
  change χ.primitiveCharacter (-1) = 1
  have hc : IsCoprime (-1 : ℤ) (N : ℤ) := (isCoprime_one_left).neg_left
  have hv := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hc
  simp only [Int.cast_neg, Int.cast_one] at hv
  exact hv.trans he

end PseudoPrime.LLS.PaperStatements
