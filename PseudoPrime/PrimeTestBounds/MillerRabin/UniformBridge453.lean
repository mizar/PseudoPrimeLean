/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformCell453
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformPrefixBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCoefficientCell
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGamma56To96
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedLower31

/-! # Coefficient-independent uniform bridge at cutoff 453 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Certified logarithm of the cutoff supplies both correction estimates. -/
private theorem log_bounds : (6.11589212 : ℝ) ≤ Real.log 453 ∧ Real.log 453 ≤ 6.11589213 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 453) (j := 9) (n := 48) (lo := 6.11589212) (hi :=
      6.11589213) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_ofScientific] at h ⊢
  exact h

/-- The finite Gamma correction is at least `1934 / 10000` at this cutoff. -/
private theorem gamma_lower :
    (1934 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log 453 + 21 / 8) := by
  have hE :=
    (Analysis.rationalLogIntervalCheck_sound (N := 1000000000000 / 12645598527) (j := 7) (n := 48)
        (lo := 4.370446065) (hi := 6) (by decide +kernel)).1
  have hF :=
    (Analysis.rationalLogIntervalCheck_sound (N := 100000000000 / 628419563) (j := 8) (n := 48)
        (lo := 4) (hi := 5.0697174296) (by decide +kernel)).2
  have hE' : (4.370446065 : ℝ) ≤ Real.log (1000000000000 / 12645598527) := by
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at hE ⊢
    exact hE
  have hF' : Real.log (100000000000 / 628419563) ≤ (5.0697174296 : ℝ) := by
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at hF ⊢
    exact hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE')
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF')
  rw [Real.exp_neg (Real.log (1000000000000 / 12645598527)), Real.exp_log (by norm_num only)] at he
  rw [Real.exp_neg (Real.log (100000000000 / 628419563)), Real.exp_log (by norm_num only)] at hf
  apply
    gamma_lower_of_bounds (a := 8.74089212) (b := 8.74089213) (E := 0.012645598527) (F :=
      0.006284195630) (by norm_num only) (by linarith only [log_bounds.1])
      (by linarith only [log_bounds.2])
      (by
        norm_num only at he ⊢; exact he)
      (by
        norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- The checked negative power and log endpoint bound the reflected sum. -/
private theorem reflected_lower :
    (1263 / 10000 : ℝ) ≤ ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 453 k := by
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 453 0.00135336188695 1 27 25 =
            true
          by decide +kernel)).1
  apply
    reflected_lower_of_bounds (W := 0.00135336188695) (Z := 8.74089212) (by norm_num only)
      (by norm_num only) (by norm_num only)
      (by
        norm_num only [Rat.cast_ofNat, Rat.cast_ofScientific] at hp ⊢; exact hp)
      (by linarith only [log_bounds.1])
  norm_num only [uniformPrefixPoly31]

/-- Under GRH, the extended finite budget yields a rejecting prime at
cutoff 453 for an odd uniform Korselt triple with log at most `241 / 5`. -/
public theorem uniform_raw_453 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ (241 / 5 : ℝ)) :
    HasRejectingPrime n 453 := by
  have hm := quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 453 0 (135342 / 100000000) 27
              25 =
            true
          by decide +kernel)).2
  have hpow : (453 : ℝ) ^ (-(27 / 25 : ℝ)) ≤ (135342 / 100000000 : ℝ) := by
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at hp ⊢
    exact hp
  have hlog : Real.log (453 : ℝ) ≤ 61161 / 10000 := log_bounds.2.trans (by norm_num only)
  have hb :=
    quarter_abel_envelope (U := 241 / 5) (P := 24552 / 10000) (s := 212837 / 10000) (t :=
      212838 / 10000) (by norm_num only) (by norm_num only) hlog hpow (by norm_num only)
      (Real.le_sqrt_of_sq_le (by norm_num only))
      (Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩) hm
  have hfull :=
    (abs_le.mp (target028_full_principal_error hg.riemann (by norm_num only : (1 : ℝ) ≤ 453))).2
  have hF :
    (∑' k : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 453 k).re ≤
      quarterUniformAbel 453 := by
    dsimp only [quarterUniformAbel]
    linarith only [hfull]
  have ht : ∀ k ∈ Finset.Ioc (0 : ℕ) 31, (k : ℝ) ≤ 453 := fun k hk ↦
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (by norm_num only [Nat.cast_ofNat])
  have hw : HasRejectingPrime n (453 : ℝ) := by
    refine
      uniform_bounds_prefix_raw (S := 6783 / 1250) hn ho hu hg (by norm_num only) le_rfl hU
        (Finset.Ioc 0 31) ht (le_of_lt target028_cell11_principal) quarter_euler_cap453 hF ?_
    have hG := gamma_lower
    have hD := reflected_lower
    norm_num only [quarterAbelEnvelope, quarterMomentPolynomial] at hb
    linarith only [hb, hG, hD]
  simpa only [Nat.cast_ofNat] using hw

end PseudoPrime.PrimeTestBounds.MillerRabin
