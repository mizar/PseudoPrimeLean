/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.WeightedMangoldt

/-!
# Comparison with the primitive inducing character

The character values agree away from factors of the level-to-conductor quotient.
This support identity and nonnegative Mangoldt weights bound the change in finite
logarithmic and reciprocal sums. The estimates apply to general complex characters.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- A nontrivial character has a nontrivial primitive inducing character.
Changing the trivial character back to the original level would otherwise make
the original character trivial. This transports nontriviality to analytic estimates. -/
theorem primitiveCharacter_ne_one {q : ℕ} (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) :
    χ.primitiveCharacter ≠ 1 := by
  intro h
  have hc := DirichletCharacter.changeLevel_primitiveCharacter χ
  rw [h, DirichletCharacter.changeLevel_one] at hc
  exact hne hc.symm

/-- At every natural index, a character equals its primitive source on units
of the original level and is zero off those units. The induction formula and
the nonunit vanishing criterion give this exact value identity.
It supplies signed level corrections before taking norms. -/
theorem apply_eq_primitiveCharacter_or_zero {q n : ℕ} (χ : DirichletCharacter ℂ q) :
    χ n = if Nat.Coprime n q then χ.primitiveCharacter n else 0 := by
  by_cases hc : Nat.Coprime n q
  · rw [ite_eq_left hc]
    simpa only [Int.cast_natCast] using
      (χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hc)).symm
  · rw [ite_eq_right hc]
    simpa only [Int.cast_natCast] using
      (DirichletCharacter.apply_eq_zero_iff χ (n : ℤ)).mpr
        (by simpa only [Nat.isCoprime_iff_coprime] using hc)

end PseudoPrime.AnalyticNumberTheory.Arithmetic
