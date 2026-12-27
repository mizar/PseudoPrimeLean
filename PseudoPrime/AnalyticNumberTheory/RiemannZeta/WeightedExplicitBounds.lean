/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrivialZeroSeriesLimit
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.FiniteZeroSums
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ContourKernelConjugation
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WeightedSumIntegral
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LogResidueAtZeroClosedForm
public import PseudoPrime.Analysis.ExplicitFormulaHelpers

/-! # Explicit weighted zeta bounds and trivial-zero corrections -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- RH bounds the logarithmic residue-ledger error after the exact trivial-zero sum
is removed. The derivative of the xi logarithmic derivative accounts for the constant error. -/
theorem abs_logResidueLedger_error_le (hRH : RiemannHypothesis) {x τ : ℝ} (hx : 1 < x) (hτ : 1 < τ)
    (m : ℕ) :
    |(riemannZetaLogContourResidueLedger x (unifiedRectangleLower m)
              (unifiedTauRectangleUpper τ m)).re -
          (x - Real.log (2 * Real.pi) * Real.log x - 1 + Real.pi ^ 2 / 24) -
          (∑
              ρ ∈
                (riemannZetaZerosInAnyRectangle (unifiedRectangleLower m)
                      (unifiedTauRectangleUpper τ m)).filter
                  (fun ρ ↦ ρ.re < 0),
              riemannZetaLogZeroContribution x ρ).re| ≤
      2 * RiemannXi.riemannZeroMass * (Real.sqrt x + 1) := by
  classical
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  let S := riemannZetaZerosInAnyRectangle (unifiedRectangleLower m) (unifiedTauRectangleUpper τ m)
  let Sn := S.filter (fun ρ ↦ ¬ρ.re < 0)
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ ↦ ρ.re < 0) (riemannZetaLogZeroContribution x)
  have hb :=
    norm_sum_riemannZetaLogZeroContribution_le hRH hxpos Sn
      (fun ρ hρ ↦ (mem_riemannZetaZerosInAnyRectangle_iff.mp (Finset.mem_filter.mp hρ).1).2)
      (fun ρ hρ ↦ not_lt.mp (Finset.mem_filter.mp hρ).2)
  have hD := RiemannXi.norm_deriv_logDeriv_zero_le_two_mass_RH hRH
  have hbridge := congrArg Complex.re RiemannXi.deriv_logDeriv_riemannXi_zero_eq
  have hbridge' :
    (deriv (logDeriv RiemannXi.riemannXi) 0).re =
      -1 + Real.pi ^ 2 / 24 + RiemannXi.qMinusOneRiemannZetaSecondLogDerivAtZero.re := by
    simpa only [Complex.add_re, Complex.neg_re, Complex.one_re, ← Complex.ofReal_pow,
      ← Complex.ofReal_ofNat 24, ← Complex.ofReal_div, Complex.ofReal_re] using hbridge
  have hre0 :
    (-RiemannXi.qMinusOneRiemannZetaSecondLogDerivAtZero -
          Complex.log (2 * Real.pi) * Complex.log x).re =
      -RiemannXi.qMinusOneRiemannZetaSecondLogDerivAtZero.re -
        Real.log (2 * Real.pi) * Real.log x := by
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, ←
      Complex.ofReal_log (mul_nonneg (by norm_num only) Real.pi_pos.le), ←
      Complex.ofReal_log hxpos.le, ← Complex.ofReal_mul, Complex.sub_re, Complex.neg_re,
      Complex.ofReal_re]
  rw [zetaLogContourResidueLedger_unifiedTau_eq hτ, riemannZetaLogResidueAtZero_eq hxpos,
    riemannZetaLogResidueAtOne_eq, Complex.add_re, Complex.add_re, hre0, Complex.ofReal_re]
  change
    |-RiemannXi.qMinusOneRiemannZetaSecondLogDerivAtZero.re - Real.log (2 * Real.pi) * Real.log x +
            x +
            (∑ ρ ∈ S, riemannZetaLogZeroContribution x ρ).re -
          (x - Real.log (2 * Real.pi) * Real.log x - 1 + Real.pi ^ 2 / 24) -
          (∑ ρ ∈ S.filter (fun ρ ↦ ρ.re < 0), riemannZetaLogZeroContribution x ρ).re| ≤
      _
  rw [← hsplit, Complex.add_re]
  have he :
    -RiemannXi.qMinusOneRiemannZetaSecondLogDerivAtZero.re - Real.log (2 * Real.pi) * Real.log x +
          x +
          ((∑ ρ ∈ S.filter (fun ρ ↦ ρ.re < 0), riemannZetaLogZeroContribution x ρ).re +
            (∑ ρ ∈ Sn, riemannZetaLogZeroContribution x ρ).re) -
        (x - Real.log (2 * Real.pi) * Real.log x - 1 + Real.pi ^ 2 / 24) -
        (∑ ρ ∈ S.filter (fun ρ ↦ ρ.re < 0), riemannZetaLogZeroContribution x ρ).re =
      ((∑ ρ ∈ Sn, riemannZetaLogZeroContribution x ρ) -
          deriv (logDeriv RiemannXi.riemannXi) 0).re := by
    rw [Complex.sub_re, hbridge']
    ring
  rw [he]
  exact
    (Complex.abs_re_le_norm _).trans
      ((norm_sub_le _ _).trans ((add_le_add hb hD).trans_eq (by ring)))

/-- RH bounds the logarithmic explicit-formula error after the full trivial-zero series
has been retained. The finite zero norm estimate passes to the weighted sum limit. -/
theorem abs_logWeightedMangoldtSum_error_le (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 < x) :
    |Arithmetic.logWeightedMangoldtSum x -
            (x - Real.log (2 * Real.pi) * Real.log x - 1 + Real.pi ^ 2 / 24) +
          riemannZetaLogTrivialZeroSeries x| ≤
      2 * RiemannXi.riemannZeroMass * (Real.sqrt x + 1) := by
  have h2 : (1 : ℝ) < 2 := by norm_num only
  have hR :=
    Analysis.tendsto_residueLedger_of_normalized
      (tendsto_zetaLogContourResidueLedger_atTop hx h2 le_rfl)
  rw [← logWeightedMangoldtSum_eq_integral (lt_trans zero_lt_one hx) h2] at hR
  have hRe := (Complex.continuous_re.tendsto _).comp hR
  simp only [Complex.ofReal_re] at hRe
  have ht := tendsto_logTrivialSum_unified hx h2
  have hlim :=
    ((hRe.sub_const (x - Real.log (2 * Real.pi) * Real.log x - 1 + Real.pi ^ 2 / 24)).sub ht).abs
  have hb :=
    le_of_tendsto hlim
      (Filter.Eventually.of_forall (fun m ↦ abs_logResidueLedger_error_le hRH hx h2 m))
  simpa only [sub_neg_eq_add] using hb

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
