/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.UnconditionalHalfScaleBudget

/-! # Primitive half-scale remainder and conductor lower bound -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-- A primitive nonprincipal character at nonzero level has level at least two.
Primitivity identifies the level with its conductor, and conductor one is equivalent
to principality. This discharges the lower-modulus condition in finite family sums. -/
theorem two_le_level_of_primitive_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) : 2 ≤ q := by
  apply (Nat.two_le_iff q).mpr
  refine ⟨NeZero.ne q, ?_⟩
  intro hq
  apply hne
  exact χ.eq_one_iff_conductor_eq_one.mpr ((DirichletCharacter.isPrimitive_def χ).mp hp |>.trans hq)

/-- Collect the low and intermediate strips, high-zero tail, and logarithmic
arithmetic remainder for one primitive character at a natural height cutoff.
The three positive constants are absolute once chosen by the unconditional
individual estimates. This separates the gap-controlled leading family error
from the explicit remainder to be absorbed by scale selection. -/
noncomputable def primitiveHalfScaleRemainderBudget (q : ℕ) (x σ : ℝ) (H : ℕ) (C K T : ℝ) : ℝ :=
  ((2 * ((H + 1 : ℕ) : ℝ) + 1) * K * (Real.log q + Real.log (4 + ((H + 1 : ℕ) : ℝ)) + 1)) *
      regularizedLowHeightMajorant x σ +
    regularizedHighZeroTailMajorant q x H T +
    C * (Real.log x + 1)

end PseudoPrime.AnalyticNumberTheory.DirichletL
