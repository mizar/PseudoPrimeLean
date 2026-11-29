/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevIntegralMain194
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevIntegralMain194Numerics

/-! # Elementary comparison formula for the integrated ψ bound -/

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The elementary integrated ψ comparison at logarithmic argument `L`.
The added constant bounds the integrated residual on `L ≥ 97/5`. -/
@[expose]
public noncomputable def simpleIntegratedPsiLog (L : ℝ) : ℝ :=
  integratedPsiMain L + 9 / 2000

/-- The comparison formula uses one logarithm of the variable and a square.
This identity supplies the numerical expression independently of zero data. -/
public theorem simpleIntegratedPsiLog_eq (L : ℝ) :
    simpleIntegratedPsiLog L =
      ((L / 2 - Real.log (5 * L / 6) + 1) ^ 2 + 1 + 5 * L / 6) / (2 * Real.pi) - 17 / 625 := by
  unfold simpleIntegratedPsiLog integratedPsiMain
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- From logarithmic height `97/5`, the elementary comparison lies at
least `1/200` below the Lee–Nosal logarithmic target, with strict inequality. -/
public theorem simpleIntegratedPsiLog_lt_target {L : ℝ} (hL : (97 / 5 : ℝ) ≤ L) :
    simpleIntegratedPsiLog L < leeNosalPsiLog L - 1 / 200 := by
  have hgap := integrated_main_gap_above_194 hL
  unfold simpleIntegratedPsiLog
  linarith only [hgap]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
