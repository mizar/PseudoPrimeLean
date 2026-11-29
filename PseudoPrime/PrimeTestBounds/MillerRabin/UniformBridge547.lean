/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformCell547
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformPrefixBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCoefficientCell
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGamma56To96
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedLower31

/-! # Coefficient-independent uniform bridge at cutoff 547 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Certified logarithm of the cutoff supplies both correction estimates. -/
private theorem log_bounds : (6.30444879 : ℝ) ≤ Real.log 547 ∧ Real.log 547 ≤ 6.30444881 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 547) (j := 10) (n := 48) (lo := 6.30444879) (hi :=
      6.30444881) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_ofScientific] at h ⊢
  exact h

/-- The finite Gamma correction is at least `1845 / 10000` at this cutoff. -/
private theorem gamma_lower :
    (1845 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log 547 + 21 / 8) := by
  have hE :=
    (Analysis.rationalLogIntervalCheck_sound (N := 250000000000 / 2876966703) (j := 7) (n := 48)
        (lo := 4.464724405) (hi := 6) (by decide +kernel)).1
  have hF :=
    (Analysis.rationalLogIntervalCheck_sound (N := 500000000000 / 2816592447) (j := 8) (n := 48)
        (lo := 4) (hi := 5.1790802982) (by decide +kernel)).2
  have hE' : (4.464724405 : ℝ) ≤ Real.log (250000000000 / 2876966703) := by
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at hE ⊢
    exact hE
  have hF' : Real.log (500000000000 / 2816592447) ≤ (5.1790802982 : ℝ) := by
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at hF ⊢
    exact hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE')
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF')
  rw [Real.exp_neg (Real.log (250000000000 / 2876966703)), Real.exp_log (by norm_num only)] at he
  rw [Real.exp_neg (Real.log (500000000000 / 2816592447)), Real.exp_log (by norm_num only)] at hf
  apply
    gamma_lower_of_bounds (a := 8.92944879) (b := 8.92944881) (E := 0.011507866812) (F :=
      0.005633184894) (by norm_num only) (by linarith only [log_bounds.1])
      (by linarith only [log_bounds.2])
      (by
        norm_num only at he ⊢; exact he)
      (by
        norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- The checked negative power and log endpoint bound the reflected sum. -/
private theorem reflected_lower :
    (1125 / 10000 : ℝ) ≤ ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 547 k := by
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 547 0.00110401172952 1 27 25 =
            true
          by decide +kernel)).1
  apply
    reflected_lower_of_bounds (W := 0.00110401172952) (Z := 8.92944879) (by norm_num only)
      (by norm_num only) (by norm_num only)
      (by
        norm_num only [Rat.cast_ofNat, Rat.cast_ofScientific] at hp ⊢; exact hp)
      (by linarith only [log_bounds.1])
  norm_num only [uniformPrefixPoly31]

/-- Under GRH, the extended finite budget yields a rejecting prime at
cutoff 547 for an odd uniform Korselt triple with log at most `263 / 5`. -/
public theorem uniform_raw_547 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ (263 / 5 : ℝ)) :
    HasRejectingPrime n 547 := by
  have hm := quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 547 0 (110410 / 100000000) 27
              25 =
            true
          by decide +kernel)).2
  have hpow : (547 : ℝ) ^ (-(27 / 25 : ℝ)) ≤ (110410 / 100000000 : ℝ) := by
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at hp ⊢
    exact hp
  have hlog : Real.log (547 : ℝ) ≤ 63047 / 10000 := log_bounds.2.trans (by norm_num only)
  have hb :=
    quarter_abel_envelope (U := 263 / 5) (P := 24977 / 10000) (s := 233880 / 10000) (t :=
      233881 / 10000) (by norm_num only) (by norm_num only) hlog hpow (by norm_num only)
      (Real.le_sqrt_of_sq_le (by norm_num only))
      (Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩) hm
  have hfull :=
    (abs_le.mp (target028_full_principal_error hg.riemann (by norm_num only : (1 : ℝ) ≤ 547))).2
  have hF :
    (∑' k : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 547 k).re ≤
      quarterUniformAbel 547 := by
    dsimp only [quarterUniformAbel]
    linarith only [hfull]
  have ht : ∀ k ∈ Finset.Ioc (0 : ℕ) 31, (k : ℝ) ≤ 547 := fun k hk ↦
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (by norm_num only [Nat.cast_ofNat])
  have hw : HasRejectingPrime n (547 : ℝ) := by
    refine
      uniform_bounds_prefix_raw (S := 11917 / 2000) hn ho hu hg (by norm_num only) le_rfl hU
        (Finset.Ioc 0 31) ht (le_of_lt target028_cell13_principal) quarter_euler_cap547 hF ?_
    have hG := gamma_lower
    have hD := reflected_lower
    norm_num only [quarterAbelEnvelope, quarterMomentPolynomial] at hb
    linarith only [hb, hG, hD]
  simpa only [Nat.cast_ofNat] using hw

end PseudoPrime.PrimeTestBounds.MillerRabin
