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

/-! Exact zeta explicit formulas with bounded real errors for LLS Lemmas 2.1 and 2.4. -/

@[expose] public section

namespace PseudoPrime.LLS

/-- Remove the nonzero contour normalization from a residue-ledger limit.
The resulting limit can be combined with convergent trivial-zero partial sums. -/
theorem tendsto_residueLedger_of_normalized {f : ℕ → ℂ} {L : ℂ}
    (h :
      Filter.Tendsto (fun m ↦ 2 * Real.pi * Complex.I * f m) Filter.atTop (nhds (Complex.I • L))) :
    Filter.Tendsto f Filter.atTop (nhds ((2 * Real.pi : ℝ)⁻¹ • L)) := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num only) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hn : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero hpi Complex.I_ne_zero
  have hl : ((2 * Real.pi : ℂ) * Complex.I)⁻¹ * (Complex.I • L) = (2 * Real.pi : ℝ)⁻¹ • L := by
    rw [smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_inv_rev]
    calc
      _ = (Complex.I⁻¹ * Complex.I) * ((2 * Real.pi : ℂ)⁻¹ * L) := by ring
      _ = _ := by rw [inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
  rw [← hl]
  exact
    (h.const_mul (((2 * Real.pi : ℂ) * Complex.I)⁻¹)).congr (fun m ↦ inv_mul_cancel_left₀ hn (f m))

/-- An absolute error bounded by a nonnegative radius is a multiple of that
radius by a real number of absolute value at most one. The zero radius is handled directly. -/
theorem exists_theta_mul_of_abs_le {y c : ℝ} (h : |y| ≤ c) : ∃ θ : ℝ, |θ| ≤ 1 ∧ y = θ * c := by
  by_cases hc : c = 0
  · have hy : y = 0 := abs_eq_zero.mp (le_antisymm (hc ▸ h) (abs_nonneg y))
    exact ⟨0, by norm_num only [abs_zero], by rw [hy, zero_mul]⟩
  · have hcpos : 0 < c := lt_of_le_of_ne ((abs_nonneg y).trans h) (Ne.symm hc)
    refine ⟨y / c, ?_, (div_mul_cancel₀ y hc).symm⟩
    rw [abs_div, abs_of_pos hcpos]
    exact (div_le_one hcpos).mpr h

open PseudoPrime.AnalyticNumberTheory.RiemannZeta PseudoPrime.AnalyticNumberTheory.RiemannXi in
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
      2 * riemannZeroMass * (Real.sqrt x + 1) := by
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
  have hD := norm_deriv_logDeriv_zero_le_two_mass_RH hRH
  have hbridge := congrArg Complex.re deriv_logDeriv_riemannXi_zero_eq
  have hbridge' :
    (deriv (logDeriv riemannXi) 0).re =
      -1 + Real.pi ^ 2 / 24 + qMinusOneRiemannZetaSecondLogDerivAtZero.re := by
    simpa only [Complex.add_re, Complex.neg_re, Complex.one_re, ← Complex.ofReal_pow,
      ← Complex.ofReal_ofNat 24, ← Complex.ofReal_div, Complex.ofReal_re] using hbridge
  have hre0 :
    (-qMinusOneRiemannZetaSecondLogDerivAtZero - Complex.log (2 * Real.pi) * Complex.log x).re =
      -qMinusOneRiemannZetaSecondLogDerivAtZero.re - Real.log (2 * Real.pi) * Real.log x := by
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, ←
      Complex.ofReal_log (mul_nonneg (by norm_num only) Real.pi_pos.le), ←
      Complex.ofReal_log hxpos.le, ← Complex.ofReal_mul, Complex.sub_re, Complex.neg_re,
      Complex.ofReal_re]
  rw [zetaLogContourResidueLedger_unifiedTau_eq hτ, riemannZetaLogResidueAtZero_eq hxpos,
    riemannZetaLogResidueAtOne_eq, Complex.add_re, Complex.add_re, hre0, Complex.ofReal_re]
  change
    |-qMinusOneRiemannZetaSecondLogDerivAtZero.re - Real.log (2 * Real.pi) * Real.log x + x +
            (∑ ρ ∈ S, riemannZetaLogZeroContribution x ρ).re -
          (x - Real.log (2 * Real.pi) * Real.log x - 1 + Real.pi ^ 2 / 24) -
          (∑ ρ ∈ S.filter (fun ρ ↦ ρ.re < 0), riemannZetaLogZeroContribution x ρ).re| ≤
      _
  rw [← hsplit, Complex.add_re]
  have he :
    -qMinusOneRiemannZetaSecondLogDerivAtZero.re - Real.log (2 * Real.pi) * Real.log x + x +
          ((∑ ρ ∈ S.filter (fun ρ ↦ ρ.re < 0), riemannZetaLogZeroContribution x ρ).re +
            (∑ ρ ∈ Sn, riemannZetaLogZeroContribution x ρ).re) -
        (x - Real.log (2 * Real.pi) * Real.log x - 1 + Real.pi ^ 2 / 24) -
        (∑ ρ ∈ S.filter (fun ρ ↦ ρ.re < 0), riemannZetaLogZeroContribution x ρ).re =
      ((∑ ρ ∈ Sn, riemannZetaLogZeroContribution x ρ) - deriv (logDeriv riemannXi) 0).re := by
    rw [Complex.sub_re, hbridge']
    ring
  rw [he]
  exact
    (Complex.abs_re_le_norm _).trans
      ((norm_sub_le _ _).trans ((add_le_add hb hD).trans_eq (by ring)))

open PseudoPrime.AnalyticNumberTheory.RiemannZeta in
/-- RH bounds the logarithmic explicit-formula error after the full trivial-zero series
has been retained. The finite zero norm estimate passes to the weighted sum limit. -/
theorem abs_logWeightedMangoldtSum_error_le (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 < x) :
    |AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum x -
            (x - Real.log (2 * Real.pi) * Real.log x - 1 + Real.pi ^ 2 / 24) +
          riemannZetaLogTrivialZeroSeries x| ≤
      2 * AnalyticNumberTheory.RiemannXi.riemannZeroMass * (Real.sqrt x + 1) := by
  have h2 : (1 : ℝ) < 2 := by norm_num only
  have hR :=
    tendsto_residueLedger_of_normalized (tendsto_zetaLogContourResidueLedger_atTop hx h2 le_rfl)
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

/-- The shifted Basel series has sum `pi^2/6`. Its missing zero-index term vanishes. -/
theorem tsum_shifted_basel_eq : (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two.summable.tsum_eq_zero_add
  have he : (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
    symm
    simpa only [Nat.cast_zero, zero_pow (by norm_num only : 2 ≠ 0), div_zero, Nat.cast_add,
      Nat.cast_one, zero_add] using h
  exact he.trans hasSum_zeta_two.tsum_eq

end PseudoPrime.LLS
