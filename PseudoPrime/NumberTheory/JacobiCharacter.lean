/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.Jacobi.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Quadratic Dirichlet characters attached to odd moduli

This file begins the character-theoretic layer by descending the numerator variable of the
Jacobi symbol to `ZMod n`.  Multiplicativity and vanishing on nonunits are inherited from the
corresponding Jacobi-symbol theorems.
-/

@[expose] public section

namespace PseudoPrime.NumberTheory

/--
For odd `n`, `PseudoPrime.NumberTheory.jacobiNumeratorCharacter n hn` is the Dirichlet character
modulo `n` whose value on a residue class represented by `a` is `J(a | n)`.
-/
def jacobiNumeratorCharacter (n : ℕ) (hn : Odd n) : DirichletCharacter ℤ n := by
  let _ : NeZero n :=
    ⟨by
      have hnmod : n % 2 = 1 := Nat.odd_iff.mp hn
      intro hzero
      subst n
      norm_num only at hnmod⟩
  exact
    { toFun := fun a => jacobiSym a.val n
      map_one' := by
        rw [ZMod.val_one_eq_one_mod]
        have hmod : ((1 % n : ℕ) : ℤ) % n = (1 : ℤ) % n := by
          simp only [Int.natCast_emod, Nat.cast_one]
          rw [Int.emod_emod]
        rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
      map_mul' := by
        intro a b
        rw [ZMod.val_mul]
        have hmod : (((a.val * b.val) % n : ℕ) : ℤ) % n = ((a.val : ℤ) * b.val) % n := by
          simp only [Int.natCast_emod, Nat.cast_mul]
          rw [Int.emod_emod]
        rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left]
      map_nonunit' := by
        intro a ha
        have hnoncop : ¬Nat.Coprime a.val n := by
          intro hcop
          apply ha
          rw [← ZMod.natCast_zmod_val a]
          exact (ZMod.isUnit_iff_coprime a.val n).mpr hcop
        have hgcd : (a.val : ℤ).gcd n ≠ 1 := by
          rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
          exact hnoncop
        exact jacobi_eq_zero_iff_not_coprime.mpr hgcd }

/-- Evaluation on the canonical representative is the defining Jacobi symbol. -/
theorem jacobiNumeratorCharacter_apply_val (n : ℕ) (hn : Odd n) (a : ZMod n) :
    jacobiNumeratorCharacter n hn a = jacobiSym a.val n :=
  rfl

/-- The character evaluated at a natural number is its Jacobi symbol modulo `n`. -/
theorem jacobiNumeratorCharacter_apply_natCast (n : ℕ) (hn : Odd n) (a : ℕ) :
    jacobiNumeratorCharacter n hn (a : ZMod n) = jacobiSym a n := by
  rw [jacobiNumeratorCharacter_apply_val, ZMod.val_natCast]
  apply jacobiSym.mod_left'
  simp only [Int.natCast_emod]
  rw [Int.emod_emod]

end PseudoPrime.NumberTheory
