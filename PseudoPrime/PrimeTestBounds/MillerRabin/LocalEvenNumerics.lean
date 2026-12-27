/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenWitness
public import PseudoPrime.LLS.PaperStatements.EndpointCorrectionIntervals

/-! # Rational local even-character correction certificates -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check a lower bound `a` for the even endpoint correction at rational radius
`q`, using a specified power-of-two scale `j` and sixteen Taylor terms. The
Boolean includes the domain, convergence, sign and polynomial inequalities;
its soundness is used to certify the local radius anchors. -/
def localCorrectionCheck (q a : ℚ) (j : ℕ) : Bool :=
  let l := Analysis.rationalLogLower q j 16
  let u := Analysis.rationalLogUpper q j 16
  decide
    (8 ≤ q ∧
      |1 - q / 2 ^ j| < 1 ∧
      0 ≤ l ∧
      0 ≤ a ∧
      a * LLS.PaperStatements.endpointCorrectionDen q u ≤
        LLS.PaperStatements.endpointCorrectionNum q l)

/-- A successful scaled rational check bounds the real even correction from
below. The Taylor enclosure, monotone numerator and denominator, and positive
denominator transfer the rational inequality. This supports every anchor scale. -/
theorem localCorrectionCheck_sound {q a : ℚ} {j : ℕ} (h : localCorrectionCheck q a j = true) :
    (a : ℝ) ≤ LLS.PaperStatements.fullEndpointEvenGapCorrection (q : ℝ) := by
  rcases of_decide_eq_true h with ⟨hq, hx, hl0, ha, hlo⟩
  have hlog := Analysis.rationalLogBounds_sound (by linarith only [hq] : (0 : ℚ) < q) j 16 hx
  have hqR : (8 : ℝ) ≤ q := by exact_mod_cast hq
  have hlR : (0 : ℝ) ≤ (Analysis.rationalLogLower q j 16 : ℚ) := by exact_mod_cast hl0
  have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hnlo := LLS.PaperStatements.endpointCorrectionNum_mono hqR hlR hlog.1
  have hdhi := LLS.PaperStatements.endpointCorrectionDen_mono hqR hlog.2
  have hdpos := LLS.PaperStatements.endpointCorrectionDen_pos hqR (hlR.trans hlog.1)
  rw [LLS.PaperStatements.endpointCorrection_eq]
  apply (le_div_iff₀ hdpos).mpr
  have hr := (Rat.cast_le (K := ℝ)).mpr hlo
  have hr' :
    (a : ℝ) *
        LLS.PaperStatements.endpointCorrectionDen (q : ℝ) (Analysis.rationalLogUpper q j 16 : ℚ) ≤
      LLS.PaperStatements.endpointCorrectionNum (q : ℝ) (Analysis.rationalLogLower q j 16 : ℚ) := by
    simpa only [Rat.cast_mul, LLS.PaperStatements.endpointCorrectionDen_cast,
      LLS.PaperStatements.endpointCorrectionNum_cast] using hr
  exact (mul_le_mul_of_nonneg_left hdhi haR).trans (hr'.trans hnlo)

end PseudoPrime.PrimeTestBounds.MillerRabin
