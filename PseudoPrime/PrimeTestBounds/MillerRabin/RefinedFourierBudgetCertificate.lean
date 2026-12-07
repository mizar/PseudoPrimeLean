/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedUKTFourierBudget
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeBudgetCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveMass
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveBudgetTotals
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixCosine
import Mathlib.Tactic.Linarith

/-! # Certified Appendix A Fourier allowance for the reflected spline -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The exact negative and positive spline totals, together with the origin
cell, bound the combined Appendix A Fourier budget for every real `S`. -/
theorem refined_fourier_budget_certified (S : ℝ) :
    refinedRefDerivativeBudget S + refinedRefMassBudget / 4 ≤ 1900 / 231 :=
  refined_fourier_budget_of_joint_totals S refined_positive_budgets_certified
    refined_negative_budget_certified

/-- At and beyond the translated right support endpoint, the certified mass
and variation budgets control the angular Fourier transform. -/
theorem refined_angular_fourier_at_support {S : ℝ} (hS : 50 + 155 / 10 ^ 8 ≤ S) (t : ℝ) :
    ‖splineAngularFourier (refinedAppendixZetaTest S) t‖ ≤
      (3800 / 231) / (1 / 4 + t ^ 2) :=
  refined_angular_fourier_of_cos_bounds (by linarith only [hS])
    refined_boundary_controls_certified (refined_fourier_budget_certified S)
    (fun v ↦ ⟨refined_reflected_cos_le_mass_at_support hS refined_boundary_controls_certified v,
      refined_cosine_sq_le_support_budget hS v refined_boundary_controls_certified⟩) t

/-- For `S ≥ 53`, the certified budget controls the angular Fourier transform
of the reflected Appendix A test at all real frequencies. -/
theorem refined_angular_fourier_certified {S : ℝ} (hS : 53 ≤ S) (t : ℝ) :
    ‖splineAngularFourier (refinedAppendixZetaTest S) t‖ ≤
      (3800 / 231) / (1 / 4 + t ^ 2) :=
  refined_angular_fourier_at_support ((by norm_num only :
    (50 + 155 / 10 ^ 8 : ℝ) ≤ 53).trans hS) t

end PseudoPrime.PrimeTestBounds.MillerRabin
