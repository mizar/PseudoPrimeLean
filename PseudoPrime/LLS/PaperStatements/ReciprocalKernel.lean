/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.InverseMellin
public import PseudoPrime.Analysis.InverseMellinShift
public import PseudoPrime.LLS.PaperStatements.MellinKernelBounds
public import PseudoPrime.Analysis.MellinWeights

/-! # A compact reciprocal Mellin kernel for finite-scale comparisons -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- Input: a kernel integrable on a vertical line and a positive Mellin argument.
Claim: multiplying by the inverse Mellin power preserves integrability.
Proof: the continuous power has constant norm along that line.
Role: supply the integrability field of new concrete kernels. -/
theorem integrable_inverseMellin_of_line {F : ℂ → ℂ} {c u : ℝ} (hu : 0 < u)
    (hF : MeasureTheory.Integrable (fun t : ℝ ↦ F ((c : ℂ) + Complex.I * t))) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦ F ((c : ℂ) + Complex.I * t) * (u : ℂ) ^ (-((c : ℂ) + Complex.I * t))) := by
  have hp : Continuous (fun t : ℝ ↦ (u : ℂ) ^ (-((c : ℂ) + Complex.I * t))) :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).neg.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
  exact
    hF.mul_bdd hp.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun _ ↦ (MellinKernel.norm_mellin_power hu).le))

/-- Input: a point different from -1/2.
Claim: the first shifted denominator does not vanish.
Proof: additive cancellation.
Role: remove the allowed simple pole when differentiating or regularizing. -/
theorem reciprocal_shift_ne_zero {s : ℂ} (hs : s ≠ -1 / 2) : s + 1 / 2 ≠ 0 := by
  intro he
  apply hs
  calc
    s = -(1 / 2 : ℂ) := eq_neg_of_add_eq_zero_left he
    _ = -1 / 2 := by ring

end PseudoPrime.LLS.PaperStatements
