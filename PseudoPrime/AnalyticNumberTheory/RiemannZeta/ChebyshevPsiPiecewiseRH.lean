/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiPiecewiseMillion
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPsiBound
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevIntegratedMargin20RH

/-! # Conditional piecewise Lee–Nosal ψ envelope -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The normalized piecewise ψ envelope, with the breakpoints at 1423,
one million, `exp 15`, and `exp 20`. It combines the finite certificate,
the two phase margins, and the integrated envelope. -/
noncomputable def psiPiecewiseEnvelope (x : ℝ) : ℝ :=
  if x < 1423 then leeNosalPsiLog (Real.log x)
  else
    if x ≤ 1000000 then 4 / 5
    else
      if x < Real.exp 15 then leeNosalPsiLog (Real.log x) - 1 / 40
      else
        if x ≤ Real.exp 20 then leeNosalPsiLog (Real.log x) - 9 / 100
        else integratedPsiEnvelope (Real.log x)

/-- Under RH and the stated low-zero hypotheses, the normalized ψ error is
bounded by the complete piecewise envelope for every `x ≥ 101`. The proof
joins the independently certified finite, phase, and integrated branches. -/
theorem psi_piecewise_of_brackets (hRH : RiemannHypothesis) (g : Fin 29 → ℝ) (hmono : StrictMono g)
    (hpos : ∀ i, 0 < g i) (hheight : ∀ i, g i ≤ 100)
    (hzero : ∀ i, riemannZeta (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) = 0)
    (hcount : zeroCount 100 ≤ 58) (hl : LowZero100LowerBounds g) (_hu : LowZero100UpperBounds g)
    {x : ℝ} (ha : 101 ≤ x) : |Chebyshev.psi x - x| / Real.sqrt x ≤ psiPiecewiseEnvelope x := by
  have hx : 0 < x := by linarith only [ha]
  unfold psiPiecewiseEnvelope
  split_ifs with h1 h2 h3 h4
  · exact Arithmetic.psi_normalized_101_1423 ha h1
  · exact Arithmetic.psi_normalized_1423_million (le_of_not_gt h1) h2
  · linarith only [(le_min_iff.mp (psi_sinc_of_RH hRH ha)).1]
  · have hL := le_of_not_gt ((Real.log_lt_iff_lt_exp hx).not.mpr h3)
    linarith only [psi_margin_from15 hRH (le_of_not_ge h2) hL]
  · exact
      (psi_integrated_envelope_of_brackets hRH g hmono hpos hheight hzero hcount hl hx
          (by
            have h := (Real.log_le_iff_le_exp hx).not.mpr h4
            linarith only [h])).1

/-- Under RH and the stated low-zero hypotheses, the normalized ψ error
is bounded by the Lee–Nosal logarithmic envelope for all `x ≥ 101`.
The unconditional finite bound and integrated sinc differences establish
this estimate under RH alone. Keep the bracket parameters for compatibility. -/
theorem psi_lee_nosal_of_brackets (hRH : RiemannHypothesis) (g : Fin 29 → ℝ)
    (_hmono : StrictMono g)
    (_hpos : ∀ i, 0 < g i) (_hheight : ∀ i, g i ≤ 100)
    (_hzero : ∀ i, riemannZeta (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) = 0)
    (_hcount : zeroCount 100 ≤ 58) (_hl : LowZero100LowerBounds g) (_hu : LowZero100UpperBounds g)
    {x : ℝ} (ha : 101 ≤ x) : |Chebyshev.psi x - x| / Real.sqrt x ≤ leeNosalPsiLog (Real.log x) := by
  exact (le_min_iff.mp (psi_sinc_of_RH hRH ha)).1.trans (sub_le_self _ (by norm_num only))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
