/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimitiveComparison

/-! # Signed Gamma parity and Euler-prefix character bounds -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- A character value one at a natural residue transfers to its primitive source.
Value one implies a unit at the original level, where induction agrees.
No primality or nonprincipal hypothesis is required. -/
theorem primitiveCharacter_apply_one_of_apply_one {q k : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ k = 1) : χ.primitiveCharacter k = 1 := by
  have hu : IsUnit (k : ZMod q) :=
    MulChar.apply_ne_zero_iff.mp
      (by
        rw [hχ]; exact one_ne_zero)
  have hc := (ZMod.isUnit_iff_coprime k q).mp hu
  have he := AnalyticNumberTheory.Arithmetic.apply_eq_primitiveCharacter_or_zero χ (n := k)
  rw [ite_eq_left hc] at he
  exact he.symm.trans hχ

end PseudoPrime.LLS.PaperStatements
