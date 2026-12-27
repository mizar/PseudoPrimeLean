/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.PaperStatements.ReciprocalGapReflectedDigamma
public import PseudoPrime.AnalyticNumberTheory.DirichletL.GammaFactorLogDeriv
public import PseudoPrime.LLS.PaperStatements.TriangularSignedGammaBounds

/-! # Signed real-axis evaluation of the adjustable left contour and witness separation -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

open AnalyticNumberTheory.DirichletL in
/-- For any character, a fixed real parity shift between zero and one half expresses its
Gamma logarithmic derivative through digamma at every point of positive real part.
Split character parity and exclude Gamma poles using positivity.
This keeps one common affine representation on the reflected line and the real axis. -/
theorem gammaFactor_logDeriv_eq_affine_digamma {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∃ κ : ℝ,
      0 ≤ κ ∧
        κ ≤ 1 / 2 ∧
        ∀ {s : ℂ},
          0 < s.re →
            logDeriv χ.gammaFactor s =
              (-Complex.log Real.pi + Complex.digamma (s / 2 + (κ : ℂ))) / 2 := by
  rcases χ.even_or_odd with he | ho
  · refine ⟨0, le_refl _, by norm_num only, ?_⟩
    intro s hs
    have hp : 0 < (s / 2).re := by
      rw [complex_div_two_re]; linarith only [hs]
    rw [gammaLogDeriv_even_eq_digamma he
        (fun n ↦ AnalyticNumberTheory.Gamma.not_neg_nat_of_re_pos hp n)]
    simp only [Complex.ofReal_zero, add_zero]
    ring
  · refine ⟨1 / 2, by norm_num only, le_refl _, ?_⟩
    intro s hs
    have hp : 0 < ((s + 1) / 2).re := by
      rw [complex_div_two_re, Complex.add_re, Complex.one_re]
      linarith only [hs]
    rw [gammaLogDeriv_odd_eq_digamma ho
        (fun n ↦ AnalyticNumberTheory.Gamma.not_neg_nat_of_re_pos hp n)]
    have hz : (s + 1) / 2 = s / 2 + ((1 / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hz]
    ring

end PseudoPrime.LLS.PaperStatements
