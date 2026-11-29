/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighPrincipalCenter

/-! # Polynomial and moment for the K186 Abel derivative -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The polynomial multiplying the exponential in the second Abel derivative. -/
noncomputable def k186AbelPoly : Polynomial ℝ :=
  let B := HighGaussianKernel.k186.realProfile
  let Q := Polynomial.C (9 / 4 : ℝ) * B - B.derivative
  Polynomial.C (9 / 4 : ℝ) * Q - Q.derivative

/-- The weight of the absolute second Abel derivative after the logarithmic substitution. -/
noncomputable def k186AbelWeight (v : ℝ) : ℝ :=
  Real.exp (-(11 / 4 : ℝ) * v) * |k186AbelPoly.eval v|

/-- The rate-five square moment of the K186 second Abel polynomial. -/
noncomputable def k186AbelSquare : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), k186AbelPoly.eval v ^ 2 * Real.exp (-5 * v)

end PseudoPrime.PrimeTestBounds.MillerRabin
