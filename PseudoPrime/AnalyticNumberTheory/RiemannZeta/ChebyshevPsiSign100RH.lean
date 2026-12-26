/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPsiPiecewiseRH
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPsiIntegrated194RH
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Signs
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaFiniteGridApprox

/-! # Piecewise and integrated ψ bounds from low-zero endpoint signs -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Under RH, certified candidate endpoint signs and the height-100 count
bound imply the requested piecewise ψ envelope for `x ≥ 101`. The zero
ordinates and their order are constructed from the sign changes. -/
theorem psi_piecewise_of_signs (hRH : RiemannHypothesis) (hs : LowZero100SignChanges)
    (hc : zeroCount 100 ≤ 58) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ psiPiecewiseEnvelope x := by
  obtain ⟨g, hm, hp, hh, hz, hl, hu⟩ := low_zero_100_of_signs hs
  exact psi_piecewise_of_brackets hRH g hm hp hh hz hc hl hu hx

/-- Under RH, the endpoint signs and height-100 count bound give the
integrated envelope and its `1/200` Lee–Nosal margin for `log x ≥ 97/5`.
The ordinate hypotheses are obtained from the sign certificate. -/
theorem psi_integrated_of_signs (hRH : RiemannHypothesis) (hs : LowZero100SignChanges)
    (hc : zeroCount 100 ≤ 58) {x : ℝ} (hx : 0 < x) (hL : (97 / 5 : ℝ) ≤ Real.log x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ integratedPsiEnvelope (Real.log x) ∧
      integratedPsiEnvelope (Real.log x) ≤ leeNosalPsiLog (Real.log x) - 1 / 200 := by
  obtain ⟨g, hm, hp, hh, hz, hl, _⟩ := low_zero_100_of_signs hs
  exact psi_integrated_envelope_of_brackets hRH g hm hp hh hz hc hl hx hL

/-- Under RH, a finite Gaussian-integral sign certificate and the
height-100 count bound give the complete piecewise ψ estimate for every
`x ≥ 101`. The sign certificate includes the explicit truncation errors. -/
theorem psi_piecewise_of_finite (hRH : RiemannHypothesis) {A : ℝ} (hA : 1 ≤ A) (N : ℕ)
    (hs : LowZero100FiniteSigns N A) (hc : zeroCount 100 ≤ 58) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ psiPiecewiseEnvelope x := by
  exact psi_piecewise_of_signs hRH (low_zero_signs_of_finite hA N hs) hc hx

/-- Under RH, a finite Gaussian-integral sign certificate and the
height-100 count bound imply the integrated ψ envelope with the stated
`1/200` margin for `log x ≥ 97/5`. -/
theorem psi_integrated_of_finite (hRH : RiemannHypothesis) {A : ℝ} (hA : 1 ≤ A) (N : ℕ)
    (hs : LowZero100FiniteSigns N A) (hc : zeroCount 100 ≤ 58) {x : ℝ} (hx : 0 < x)
    (hL : (97 / 5 : ℝ) ≤ Real.log x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ integratedPsiEnvelope (Real.log x) ∧
      integratedPsiEnvelope (Real.log x) ≤ leeNosalPsiLog (Real.log x) - 1 / 200 := by
  exact psi_integrated_of_signs hRH (low_zero_signs_of_finite hA N hs) hc hx hL

/-- Under RH, the compact-integral sign certificate with rational error
margin and the height-100 count bound imply the complete piecewise ψ
estimate for every `x ≥ 101`. -/
theorem psi_piecewise_of_compact (hRH : RiemannHypothesis) (hs : LowZero100CompactSigns)
    (hc : zeroCount 100 ≤ 58) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ psiPiecewiseEnvelope x := by
  exact psi_piecewise_of_signs hRH (low_zero_signs_of_compact hs) hc hx

/-- Under RH, an explicit Taylor-sum endpoint certificate and the
height-100 count bound imply the complete piecewise ψ estimate for every
`x ≥ 101`. All analytic and quadrature errors are included in the fixed
rational sign margin. -/
theorem psi_piecewise_of_taylor (hRH : RiemannHypothesis) (hs : LowZero100TaylorSigns)
    (hc : zeroCount 100 ≤ 58) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ psiPiecewiseEnvelope x := by
  exact psi_piecewise_of_signs hRH (low_zero_signs_of_taylor hs) hc hx

/-- Under RH, the explicit finite coefficient comparisons and the
height-100 count bound imply the piecewise ψ estimate for `x ≥ 101`.
The comparisons contain the proved analytic and quadrature error margins. -/
theorem psi_piecewise_of_explicit (hRH : RiemannHypothesis) (hs : LowZero100ExplicitSigns)
    (hc : zeroCount 100 ≤ 58) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ psiPiecewiseEnvelope x := by
  exact psi_piecewise_of_taylor hRH (low_zero_taylor_of_explicit hs) hc hx

/-- Under RH, the normalized Chebyshev ψ error is bounded by the complete piecewise
envelope for every `x ≥ 101`. The proof supplies the certified endpoint signs and the
independent height-100 count bound to the existing interval estimates. -/
theorem psi_piecewise_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ psiPiecewiseEnvelope x := by
  exact psi_piecewise_of_signs hRH low_zero_100_sign_changes (zero_count_100_le_58_of_RH hRH) hx

/-- Under RH, for positive `x` with `log x ≥ 97/5`, the normalized Chebyshev ψ error is at
most the integrated envelope, which is at most the Lee–Nosal expression minus `1/200`.
The low-zero sign and count inputs are supplied by internal proofs. -/
theorem psi_integrated_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x)
    (hL : (97 / 5 : ℝ) ≤ Real.log x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ integratedPsiEnvelope (Real.log x) ∧
      integratedPsiEnvelope (Real.log x) ≤ leeNosalPsiLog (Real.log x) - 1 / 200 := by
  exact psi_integrated_of_signs hRH low_zero_100_sign_changes (zero_count_100_le_58_of_RH hRH) hx hL

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
