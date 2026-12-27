/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.DirichletCharacter
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import PseudoPrime.NumberTheory.JacobiCharacter
public import PseudoPrime.NumberTheory.JacobiCongruence
public import Mathlib.NumberTheory.FundamentalDiscriminant

/-!
# Conductors of quadratic Dirichlet characters

Certify the complex quadratic characters of conductors four and eight. At odd squarefree
levels, the Jacobi numerator character is primitive; quadratic reciprocity and the law
at two give its negative-discriminant values. These evaluations accompany primitivity
and odd parity when constructing a character for a negative odd fundamental discriminant.
-/

@[expose] public section

namespace PseudoPrime.NumberTheory

/-- The complex-valued Jacobi numerator character at an odd level `n`.
Its value on an integer `a` is the complex cast of the Jacobi symbol `(a | n)`.
It supplies the character attached to a negative odd fundamental discriminant. -/
def complexJacobiNumeratorCharacter (n : ℕ) (hn : Odd n) : DirichletCharacter ℂ n :=
  (jacobiNumeratorCharacter n hn).ringHomComp (Int.castRingHom ℂ)

/-- The Jacobi numerator character at an odd squarefree level is primitive.
A proper conductor misses a prime factor; a CRT residue is one modulo the conductor
but has Jacobi symbol minus one and is coprime to the full level.
This contradicts the factor-through evaluation at that residue. -/
theorem complexJacobiNumeratorCharacter_isPrimitive (n : ℕ) (hn : Odd n) (hsq : Squarefree n) :
    (complexJacobiNumeratorCharacter n hn).IsPrimitive := by
  let χ := complexJacobiNumeratorCharacter n hn
  change χ.conductor = n
  apply Nat.dvd_antisymm (DirichletCharacter.conductor_dvd_level χ)
  by_contra hnot
  obtain ⟨a, _haodd, ha, hj, hcop⟩ :=
    exists_odd_modEq_jacobi_neg_one_coprime hn hsq (DirichletCharacter.conductor_dvd_level χ) hnot
      (Odd.pos hn)
  have hone :=
    factorsThrough_apply_eq_one_of_one_modEq (DirichletCharacter.factorsThrough_conductor χ) ha hcop
  have hval : χ (a : ℤ) = (-1 : ℂ) := by
    change (jacobiNumeratorCharacter n hn ((a : ℤ) : ZMod n) : ℂ) = -1
    rw [Int.cast_natCast, jacobiNumeratorCharacter_apply_natCast, hj]
    norm_num only
  rw [hval] at hone
  norm_num only at hone

/-- Evaluation of the complex Jacobi numerator character on any integer is its Jacobi symbol.
Reduce the integer modulo the level and use the modular invariance of the Jacobi symbol.
This evaluation formula also determines parity at minus one. -/
theorem complexJacobiNumeratorCharacter_apply_int (n : ℕ) (hn : Odd n) (a : ℤ) :
    complexJacobiNumeratorCharacter n hn (a : ZMod n) = (jacobiSym a n : ℂ) := by
  let : NeZero n := ⟨(Odd.pos hn).ne'⟩
  change (jacobiSym ((a : ZMod n).val) n : ℂ) = _
  congr 1
  apply jacobiSym.mod_left'
  rw [ZMod.val_intCast, Int.emod_emod]

/-- The complex Jacobi numerator character takes values only in zero, one and minus one.
Transfer the Jacobi symbol trichotomy through the integer-to-complex ring homomorphism.
This certifies that the constructed primitive character is quadratic. -/
theorem complexJacobiNumeratorCharacter_isQuadratic (n : ℕ) (hn : Odd n) :
    (complexJacobiNumeratorCharacter n hn).IsQuadratic := by
  have h : (jacobiNumeratorCharacter n hn).IsQuadratic := by
    intro a
    exact jacobiSym.trichotomy a.val n
  exact h.comp (Int.castRingHom ℂ)

end PseudoPrime.NumberTheory
