/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Lucas probable-prime specification

The initial Lucas interface covers the Selfridge branch `(D / n) = -1`, for
which the tested index is `n + 1`.  Other Jacobi values use the `n - 1`
fallback so that the executable index remains total; stronger admissibility
conditions are imposed by the later prime-completeness theorems.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest

/--
If jacobiSym D n=-1, D is nonsquare in ZMod n, without a primality assumption.
Apply the Jacobi nonsquare theorem; this excludes a degenerate discriminant
in Lucas parameter and cancellation arguments.
-/
theorem lucasDiscriminant_not_isSquare_of_jacobi_neg_one {D : ℤ} {n : ℕ}
    (hjacobi : jacobiSym D n = -1) : ¬IsSquare (D : ZMod n) := by
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hjacobi

/--
Select n+1 when jacobiSym D n=-1, and the truncated natural difference n-1 otherwise.
This total index is used by ordinary and Strong Lucas tests. The fallback covers all
other Jacobi values and is not itself an admissibility guarantee.
-/
def lucasProbablePrimeIndex (n : ℕ) (D : ℤ) : ℕ :=
  if jacobiSym D n = -1 then n + 1 else n - 1

/--
When jacobiSym D n=-1, the selected Lucas index is exactly n+1.
Unfold the branch definition; this specializes Selfridge and shared terminal-scan formulas.
-/
theorem lucasProbablePrimeIndex_of_jacobi_eq_neg_one {n : ℕ} {D : ℤ}
    (hjacobi : jacobiSym D n = -1) : lucasProbablePrimeIndex n D = n + 1 := by
  simp only [lucasProbablePrimeIndex, hjacobi, ite_true]

end PseudoPrime.PrimeTest
