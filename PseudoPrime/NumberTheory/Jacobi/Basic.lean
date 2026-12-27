/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Jacobi-symbol zero criteria and prime-factor witnesses

Mathlib supplies the general Jacobi-symbol theory. This file exposes its zero criterion and
extracts prime-denominator witnesses from Jacobi values at composite denominators.
-/

@[expose] public section

namespace PseudoPrime.NumberTheory

/--
For a nonzero denominator, the Jacobi symbol vanishes exactly when the numerator and denominator
are not coprime.  This exposes mathlib's existing zero criterion without rebuilding its proof.
-/
theorem jacobi_eq_zero_iff_not_coprime {a : ℤ} {n : ℕ} [NeZero n] :
    jacobiSym a n = 0 ↔ a.gcd n ≠ 1 :=
  jacobiSym.eq_zero_iff_not_coprime

/-- The Jacobi symbol distributes over a finite product in its denominator. -/
theorem jacobiSym_finset_prod_right (a : ℤ) (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ s, f p ≠ 0) :
    jacobiSym a (∏ p ∈ s, f p) = ∏ p ∈ s, jacobiSym a (f p) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, jacobiSym.one_right]
  | @insert p s hp ih =>
    have hpne : f p ≠ 0 := hf p (Finset.mem_insert_self p s)
    have hsne : ∏ q ∈ s, f q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => hf q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, jacobiSym.mul_right' a hpne hsne]
    exact congrArg (jacobiSym a (f p) * ·) (ih fun q hq => hf q (Finset.mem_insert_of_mem hq))

end PseudoPrime.NumberTheory
