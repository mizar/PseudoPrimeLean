/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPolePhaseBound
public import PseudoPrime.LLS.PaperStatements.MellinKernelExplicitFormula

/-! Contour formula and three-character arithmetic bound for the refined kernel. -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The pole residue and the two contour integrals on the fixed lines ±9/16. -/
noncomputable def refinedContourRemainder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ℂ :=
  let W := fun s : ℂ ↦ refinedSixPoleKernel.function s * (x : ℂ) ^ s
  LLS.PaperStatements.MellinKernel.weightedResidue refinedSixPoleKernel
      (fun z : ℂ ↦ χ.completedLFunction (z + 1 / 2)) x (-1 / 2) +
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ,
        -logDeriv χ.completedLFunction (((-9 / 16 : ℝ) : ℂ) + Complex.I * t + 1 / 2) *
          W (((-9 / 16 : ℝ) : ℂ) + Complex.I * t)) +
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ,
        logDeriv χ.gammaFactor ((((9 / 16 : ℝ) : ℂ) + Complex.I * t) + 1 / 2) *
          W (((9 / 16 : ℝ) : ℂ) + Complex.I * t))

/-- Under GRH, the refined arithmetic sum equals the contour remainder minus its zero sum. -/
theorem refined_contour_formula {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    (∑' n : ℕ, refinedSixPoleKernel.summand χ x n) =
      refinedContourRemainder χ x - ∑' ρ : ℂ, refinedSixPoleKernel.oscillatingZeroTerm χ x ρ := by
  have hd : refinedSixPoleKernel.delta = (1 / 8 : ℝ) := by
    norm_num only [refinedSixPoleKernel, LLS.PaperStatements.rationalPoleMellinKernel]
    apply min_eq_right
    norm_num only
  have h :=
    LLS.PaperStatements.MellinKernel.tsum_summand_eq_completed_residue_formula refinedSixPoleKernel
      hq hGRH hp hne hinv (a := (-9 / 16 : ℝ)) (b := 9 / 16) (by norm_num only)
      (by
        rw [hd]; norm_num only)
      (by
        rw [hd]; norm_num only)
      (by norm_num only) (by norm_num only) hx (by norm_num only) (by norm_num only)
  dsimp only [refinedContourRemainder] at *
  linear_combination h

end PseudoPrime.PrimeTestBounds.MillerRabin
