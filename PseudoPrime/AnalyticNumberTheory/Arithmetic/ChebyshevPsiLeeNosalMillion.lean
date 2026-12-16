/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.PsiEnvelopeLow
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiSqrtLeeNosal1423

/-! # Lee–Nosal psi bound through one million -/

public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- For every real x from 101 through one million, the psi error is bounded
by the Lee–Nosal coefficient minus 299/10000 times the square root of x.
Use the polynomial near 223 and the sharp joint certificate from 1423. -/
theorem psi_margin_million {x : ℝ} (ha : 101 ≤ x) (hb : x ≤ 1000000) :
    JointChebyshev.psiMargin x := by
  rcases lt_or_ge x 1423 with h | h
  · exact JointChebyshev.psi_margin_low ha h
  · exact psi_margin_1423_million h hb

/-- Dropping the margin gives the unconditional Lee–Nosal bound on [101,1000000]. -/
theorem psi_lee_nosal_101_million {x : ℝ} (ha : 101 ≤ x) (hb : x ≤ 1000000) :
    |Chebyshev.psi x - x| ≤
      Real.sqrt x * (Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi)) := by
  exact (psi_margin_million ha hb).envelope

end PseudoPrime.AnalyticNumberTheory.Arithmetic
