/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleStationary
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeadPhase

/-! # Phase savings for triangular averages -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The selected critical-line ordinates, each counted once with its
conjugate, contribute this amount to the absolute reciprocal majorant. -/
@[expose]
noncomputable def triangleMass {n : ℕ} (g : Fin n → ℝ) (a : ℝ) : ℝ :=
  ∑ i, 2 * Analysis.triangleModulus (a * g i) / g i

/-- The signed selected phase in a forward or backward average, before
normalization. The signed displacement b may be positive or negative. -/
@[expose]
noncomputable def trianglePhaseAverage {n : ℕ} (g : Fin n → ℝ) (L b : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, 2 * (1 - v) * zeroHeadPhase g (L + b * v)

/-- The normalized explicit-formula budget with the selected pairs
retained in the signed phase. The displacement b equals either ±a. -/
@[expose]
noncomputable def triangleWindowCost {n : ℕ} (g : Fin n → ℝ) (L t b : ℝ) : ℝ :=
  let a := triangleScale L t
  t / (2 * Real.pi) * Real.exp (2 * a / 3) +
    Real.exp (a / 6) *
      ((∑' ρ, triangleZeroWeight a ρ) - triangleMass g a + |trianglePhaseAverage g L b|) +
    2 / Real.exp (L / 2)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
