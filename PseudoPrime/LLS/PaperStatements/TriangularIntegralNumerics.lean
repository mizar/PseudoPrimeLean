/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.PaperStatements.MellinKernelFiniteContour
public import PseudoPrime.LLS.PaperStatements.TriangularKernel

/-! # Numerical alpha-18 integral bounds

The common logarithmic integral is at most twenty-two.
Mellin normalization gives explicit conductor-free remainder constants.
-/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- For any positive triangular parameter, function F and real scale x,
the designated weighted residue at -1/2 is zero. The regularized entire kernel
has factor s+1/2, which vanishes there. No character or GRH hypothesis is needed.
This removes the pole term from the triangular absolute zero-mass formula. -/
theorem triangular_weightedResidue_pole_eq_zero {a : ℝ} (ha : 0 < a) (F : ℂ → ℂ) (x : ℝ) :
    MellinKernel.weightedResidue (triangularMellinKernel ha) F x (-1 / 2) = 0 := by
  simp only [MellinKernel.weightedResidue, ite_true]
  change
    -logDeriv F (-1 / 2) *
        (((-1 / 2 : ℂ) + 1 / 2) * Analysis.triangularMellinFunction a (-1 / 2) *
          (x : ℂ) ^ (-1 / 2 : ℂ)) =
      0
  rw [show (-1 / 2 : ℂ) + 1 / 2 = 0 by ring, zero_mul, zero_mul, mul_zero]

end PseudoPrime.LLS.PaperStatements
