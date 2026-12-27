/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleHalfPoint
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianDirectMiddleResidual

/-! # Two decay profiles for the middle Gaussian residual -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The Euler term decays at the pole rate and the reflected conductor
term at the pole rate minus one half. -/
public noncomputable def middleResidualRates (a : ℝ) : Fin 2 → ℝ :=
  Fin.cases a (fun _ ↦ a - 1 / 2)

/-- In the subtracted decay sum the Euler lower polynomial has negative
sign and the shifted reflected conductor polynomial has positive sign. -/
public noncomputable def middleResidualProfiles (a b κ : ℝ) (B E : Polynomial ℝ) :
    Fin 2 → Polynomial ℝ :=
  Fin.cases (-E)
    (fun _ ↦
      Polynomial.C (2 * κ * Real.exp (-a * b) / gaussianDirectScale) *
        B.comp (Polynomial.X + Polynomial.C b))

/-- The two profiles put the scalar inequality in the same residual form
used by the endpoint and curvature lemmas. -/
public theorem middle_residual_profiles_eq (a b κ s β : ℝ) (B E : Polynomial ℝ) (x : ℝ) :
    gaussianMidResidual s 0 β (middleResidualRates a) (middleResidualProfiles a b κ B E) x =
      s * Real.exp (x / 2) - β / 4 * x ^ 2 + Real.exp (-a * x) * E.eval x -
        Real.exp (-(a - 1 / 2) * x) *
          ((2 * κ * Real.exp (-a * b) / gaussianDirectScale) * B.eval (x + b)) := by
  have h₁ : middleResidualRates a 1 = a - 1 / 2 := rfl
  have hP :
    middleResidualProfiles a b κ B E 1 =
      Polynomial.C (2 * κ * Real.exp (-a * b) / gaussianDirectScale) *
        B.comp (Polynomial.X + Polynomial.C b) :=
    rfl
  rw [gaussianMidResidual, gaussianDecaySum, Fin.sum_univ_two, h₁, hP]
  simp only [middleResidualRates, middleResidualProfiles, Fin.cases_zero, Polynomial.eval_neg,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, add_zero, mul_neg]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
