/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Elementary norm estimates for the Riemann zeta function. -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- If `Re w > 1`, then `w` avoids every pole of `Γ` and the point `1`, which is what
`riemannZeta_one_sub` needs as side conditions. -/
theorem side_conditions_of_one_lt_re {w : ℂ} (hw : 1 < w.re) : (∀ n : ℕ, w ≠ -n) ∧ w ≠ 1 := by
  refine ⟨fun n hn => ?_, fun h => ?_⟩
  · have hre := congrArg Complex.re hn
    rw [Complex.neg_re, Complex.natCast_re] at hre
    linarith only [hw, hre, Nat.cast_nonneg (α := ℝ) n]
  · rw [h] at hw
    simp only [Complex.one_re, lt_self_iff_false] at hw

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
