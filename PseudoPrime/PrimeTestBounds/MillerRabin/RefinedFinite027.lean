/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
public import Mathlib.NumberTheory.Chebyshev
public import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027Cutoff
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFixedTail
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedOverlapDeficit
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleGammaBound
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeLower
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCorrelationDecay
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineExactNorm
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianThroughMiddle
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterion
import PseudoPrime.PrimeTestBounds.MillerRabin.RejectingPrimeStrict
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The finite coefficient 0.27 with the refined spline -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For a nonnegative input logarithm `L`, reducing the coefficient to 0.27
increases the main-term cost by at most `0.000162 * L`. The comparison uses the exact norm and a
rational lower bound for the square root of the new coefficient. -/
private theorem refined_finite027_mass_gap {L : ℝ} (hL : 0 ≤ L) :
    2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * L / 3 -
        refinedAppendixMass * Real.sqrt (0.27 * L ^ 2) ≤
      0.000162 * L := by
  let N := ∫ u : ℝ, refinedSplineLinear u ^ 2
  let C : ℝ := 1.2828550359318288975508
  have hN : 0 ≤ N ∧ N ≤ 2.14 := by
    rw [show N = _ from refined_spline_norm_exact]
    exact ⟨by norm_num only, by norm_num only⟩
  have hJ : C * N ≤ refinedAppendixMass := refined_appendix_mass_certified.le
  have hR : (0.51961524 : ℝ) ≤ Real.sqrt 0.27 :=
    (Real.le_sqrt (by norm_num only) (by norm_num only)).mpr (by norm_num only)
  have hdiff : 2 / 3 - C * Real.sqrt 0.27 ≤ 2 / 3 - C * 0.51961524 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hR (by norm_num only [C])) _
  have hcoef : N * (2 / 3 - C * Real.sqrt 0.27) ≤ 0.000162 :=
    (mul_le_mul_of_nonneg_left hdiff hN.1).trans
      ((mul_le_mul_of_nonneg_right hN.2 (by norm_num only [C])).trans (by norm_num only [C]))
  have hscale :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ (Real.sqrt_nonneg (0.27 : ℝ))) hL
  rw [Real.sqrt_mul (by norm_num only : (0 : ℝ) ≤ 0.27), Real.sqrt_sq hL]
  calc
    _ ≤ 2 * N * L / 3 - (C * N * Real.sqrt 0.27) * L := by
      apply sub_le_sub_left
      simpa only [mul_assoc] using hscale
    _ = (N * (2 / 3 - C * Real.sqrt 0.27)) * L := by ring
    _ ≤ 0.000162 * L := mul_le_mul_of_nonneg_right hcoef hL

/-- In the remaining finite interval, the cutoff-dependent Chebyshev
deficit allowance rules out an all-pass uniform triple. The allowance uses
the saving from the four overlap intervals and the exact input logarithm. -/
private theorem refined_finite027_ukt {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : Real.log n ∈ Set.Icc (245354 : ℝ) 300000)
    (hpsi :
      let X := 0.27 * Real.log n ^ 2
      X - finite027PsiAllowance X * Real.sqrt X ≤ Chebyshev.psi X) :
    HasRejectingPrime n (0.27 * Real.log n ^ 2) := by
  apply uniform_witness_from_factors hn ho hu
  intro p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr
  refine Classical.byContradiction fun hno ↦ ?_
  let X := 0.27 * Real.log n ^ 2
  have hpass (l : ℕ) (hl : l.Prime) (hb : (l : ℝ) ≤ X) :
    PrimeTest.StrongMillerRabinPass n (l : ZMod n) :=
    Classical.byContradiction fun hf ↦ hno ⟨l, hl, hb, hf⟩
  have hL₀ := (by norm_num only : (0 : ℝ) < 245354).trans_le hL.1
  have hX : 0 < X := mul_pos (by norm_num only) (sq_pos_of_pos hL₀)
  obtain ⟨hlo, hhi⟩ := finite027_log_band hL
  have hS : 23 ≤ Real.log X := (by norm_num only : (23 : ℝ) ≤ 23.51).trans hlo
  have hhiX : Real.log X ≤ 23.914 := hhi
  have hU : Real.log X ≤ 24 := hhiX.trans (by norm_num only)
  have hmain :=
    refined_mid_prime_upper_with_terms hGRH hn ho hu hprod hp hq hr hpass refined_correlation_decay
      refined_correlation_pole_certified
  have harch :=
    refined_mid_arch_low_le hp hq hr (X := X) (c := 0.27) rfl hL₀ (by norm_num only) hS
      refined_correlation_decay
  have hDef :=
    refined_corr_deficit_le_fifteen hGRH.riemann hn ho hu hprod hp hq hr hX
      ((by norm_num only : (23.5 : ℝ) ≤ 23.51).trans hlo) hU hpass
  dsimp only [refinedMidArchCorrection] at hmain harch
  have hB := finite027_psi_allowance_ge (finite027_cutoff_band hL).2
  have hB₀ : 0 ≤ finite027PsiAllowance X := (by norm_num only : (0 : ℝ) ≤ 5).trans hB
  have hB₁ : finite027PsiAllowance X ≤ 5 + 0.000118 * (300000 - Real.log n) :=
    finite027_psi_allowance_le hL.2
  have hlow :=
    refined_prime_lower_log23_of_psi hGRH.riemann hn ho hu hprod hp hq hr hX hS hB₀ hpsi hpass
  have hexp := refined_mid_exp23_le hS
  have hgap := refined_finite027_mass_gap hL₀.le
  change
    2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 - refinedAppendixMass * Real.sqrt X ≤
      0.000162 * Real.log n at hgap
  linarith only [hmain, harch, hDef, hhiX, hlow, hexp, hgap, hB₁, hL.2]

/-- Under GRH, a one-sided Chebyshev deficit bound on the residual cutoff
interval gives a rejecting prime through log 300000 with coefficient 0.27.
The Gaussian theorem handles the initial interval and the quarter-square
theorem covers non-uniform inputs. -/
public theorem refined_witness_027_of_psi {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 300000)
    (hpsi :
      ∀ X ∈ Set.Icc (406340450883 / 25 : ℝ) 24300000000,
        X - finite027PsiAllowance X * Real.sqrt X ≤ Chebyshev.psi X) :
    HasRejectingPrime n (max 2 (0.27 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 245354
  · exact
      (witness_2699999999_to245354 hn ho hc hGRH hlow).mono
        (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))
  have hL : Real.log n ∈ Set.Icc (245354 : ℝ) 300000 := ⟨le_of_not_ge hlow, hU⟩
  by_cases hu : UniformKorseltTriple n
  · exact
      (refined_finite027_ukt hn ho hu hGRH hL (hpsi _ (finite027_cutoff_band hL))).mono
        (le_max_right _ _)
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- With GRH and the residual Chebyshev lower bound, an odd input greater
than one through log 300000 is prime exactly when every prime base through
the coefficient-0.27 cutoff or two passes the strong test. -/
public theorem refined_prime_027_of_psi {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 300000)
    (hpsi :
      ∀ X ∈ Set.Icc (406340450883 / 25 : ℝ) 24300000000,
        X - finite027PsiAllowance X * Real.sqrt X ≤ Chebyshev.psi X) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.27 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine ⟨fun h ↦ Classical.byContradiction fun hc ↦ ?_, fun hp p hprime hb ↦ ?_⟩
  · obtain ⟨p, hp, hb, hf⟩ := refined_witness_027_of_psi hn ho hc hGRH hU hpsi
    exact hf (h p hp hb)
  · have hcoef : 0.27 * Real.log n ^ 2 ≤ Real.log n ^ 2 := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (by norm_num only : (0.27 : ℝ) ≤ 1) (sq_nonneg (Real.log n))
    exact prime_pass_of_log_sq ho hp hprime (hb.trans (max_le_max_left _ hcoef))

/-- With the same residual lower bound and GRH, a composite odd input
whose logarithm is between 8 and 300000 has a rejecting prime strictly
below the cutoff with coefficient 0.27. -/
public theorem refined_strict_witness_027_of_psi {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hL : 8 ≤ Real.log n)
    (hU : Real.log n ≤ 300000)
    (hpsi :
      ∀ X ∈ Set.Icc (406340450883 / 25 : ℝ) 24300000000,
        X - finite027PsiAllowance X * Real.sqrt X ≤ Chebyshev.psi X) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.27 * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hpow := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 8) hL 2
  have hcut :=
    (by norm_num only : (2 : ℝ) ≤ 0.27 * (8 : ℝ) ^ 2).trans
      (mul_le_mul_of_nonneg_left hpow (by norm_num only))
  have hw := refined_witness_027_of_psi hn ho hc hGRH hU hpsi
  have he : (((27 / 100 : ℚ) : ℝ)) = 0.27 := by norm_num only
  rw [max_eq_right hcut, ← he] at hw
  rw [← he]
  exact hw.exists_strict_rat hn (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
