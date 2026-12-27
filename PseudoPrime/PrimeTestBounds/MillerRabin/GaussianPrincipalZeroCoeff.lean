/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianComplexLogPoly
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianPrincipalZeroPhase
import Mathlib.Tactic.Ring

/-! # Finite evaluation of the centered principal zero coefficient -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For a nontrivial zero, the centered coefficient is a finite combination of
two exactly evaluated complex log-polynomial moments and the middle endpoint. -/
public theorem principal_zero_coeff_finite (B : Polynomial ℝ) {d b : ℝ} (hd : 0 < d) (hb : 0 < b)
    {ρ : ℂ} (hρ : riemannZeta ρ = 0 ∧ 0 ≤ ρ.re) :
    let W := fun u : ℝ ↦ u ^ d * B.eval (b - Real.log u)
    let F := fun u : ℝ ↦ u * deriv W u
    let D :=
      Polynomial.C (d ^ 2) * B - Polynomial.C (2 * d) * B.derivative + B.derivative.derivative
    let s := (d : ℂ) + ρ
    principalZeroCoeff (deriv F) (F 1) (Real.exp b) ρ =
      (-(AnalyticNumberTheory.RiemannZeta.riemannZetaZeroMultiplicity ρ : ℂ) / ρ ^ 2) *
        (4 * complexLogPolyMoment D b s - ((Real.exp b : ℝ) : ℂ) ^ s * complexLogPolyMoment D 0 s -
          4 * (F 1 : ℂ)) := by
  intro W F D s
  let c := -(AnalyticNumberTheory.RiemannZeta.riemannZetaZeroMultiplicity ρ : ℂ) / ρ ^ 2
  let f := fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * Complex.ofReal (D.eval (b - Real.log u))
  have hs : 0 < s.re := by
    change 0 < ((d : ℂ) + ρ).re
    rw [Complex.add_re, Complex.ofReal_re]
    exact add_pos_of_pos_of_nonneg hd hρ.2
  have he (u : ℝ) (hu : 0 < u) :
    deriv F u • AnalyticNumberTheory.RiemannZeta.nontrivialLogZeroTerm u ρ = c * f u := by
    rw [show deriv F u = _ from (reflected_log_weight_second B d b hu).deriv,
      AnalyticNumberTheory.RiemannZeta.nontrivialLogZeroTerm, ite_eq_left hρ]
    simp only [AnalyticNumberTheory.RiemannZeta.riemannZetaLogZeroContribution, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_cpow hu.le, Complex.ofReal_sub, Complex.ofReal_one, f, c,
      s]
    rw [show (d : ℂ) + ρ - 1 = ((d : ℂ) - 1) + ρ by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
    ring
  have hi₁ := complex_log_poly_cutoff D b hs zero_lt_one
  have hi₂ := complex_log_poly_cutoff D b hs (Real.exp_pos b)
  have hle := Real.one_le_exp_iff.mpr hb.le
  have hi₃ : IntervalIntegrable f MeasureTheory.volume 1 (Real.exp b) := by
    apply hi₂.1.mono_set
    rw [Set.uIcc_of_le hle, Set.uIcc_of_le (Real.exp_pos b).le]
    exact Set.Icc_subset_Icc zero_le_one le_rfl
  have hsum := intervalIntegral.integral_add_adjacent_intervals hi₁.1 hi₃
  have ha :
    (∫ u in (0 : ℝ)..1, deriv F u • AnalyticNumberTheory.RiemannZeta.nontrivialLogZeroTerm u ρ) =
      c * ∫ u in (0 : ℝ)..1, f u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun u hu ↦ he u hu.1)
  have hb' :
    (∫ u in (1 : ℝ)..Real.exp b,
        deriv F u • AnalyticNumberTheory.RiemannZeta.nontrivialLogZeroTerm u ρ) =
      c * ∫ u in (1 : ℝ)..Real.exp b, f u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le hle (fun u hu ↦ he u (zero_lt_one.trans hu.1))
  have h₁ : (∫ u in (0 : ℝ)..1, f u) = complexLogPolyMoment D b s := by
    simpa only [Complex.ofReal_one, Complex.one_cpow, Real.log_one, sub_zero, one_mul] using hi₁.2
  have h₂ :
    (∫ u in (0 : ℝ)..Real.exp b, f u) =
      ((Real.exp b : ℝ) : ℂ) ^ s * complexLogPolyMoment D 0 s := by
    simpa only [Real.log_exp, sub_self] using hi₂.2
  have h₃ :
    (∫ u in (1 : ℝ)..Real.exp b, f u) =
      ((Real.exp b : ℝ) : ℂ) ^ s * complexLogPolyMoment D 0 s - complexLogPolyMoment D b s := by
    rw [← h₁, ← h₂, ← hsum, add_sub_cancel_left]
  rw [principalZeroCoeff, ha, hb', h₁, h₃]
  simp only [AnalyticNumberTheory.RiemannZeta.nontrivialLogZeroTerm, ite_eq_left hρ,
    AnalyticNumberTheory.RiemannZeta.riemannZetaLogZeroContribution, Complex.ofReal_one,
    Complex.one_cpow, mul_one]
  change _ = c * _
  dsimp only [c]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
