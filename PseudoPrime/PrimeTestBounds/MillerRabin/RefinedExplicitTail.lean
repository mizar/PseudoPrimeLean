/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFixedTail
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeLower
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalarShape
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCorrelationDecay
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNormCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Explicit entry for arbitrary refined-spline tail coefficients -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, an odd composite above the explicit entry for a real
coefficient strictly above the critical value has a prime strong
Miller–Rabin witness strictly below that coefficient times the squared
logarithm. The uniform case uses the certified prime sums at the midpoint
coefficient, where the signed correction to the upper bound is negative. -/
theorem refined_witness_at_tail_entry {n : ℕ} {c : ℝ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hCoeff : 4 / (9 * (1.28285503593182889755 : ℝ) ^ 2) < c)
    (hEntry : refinedSplineTailEntry 1.28285503593182889755 2 c ≤ Real.log n) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  let C : ℝ := 1.28285503593182889755
  let d := (c + 4 / (9 * C ^ 2)) / 2
  let X := d * Real.log n ^ 2
  have hmid : 4 / (9 * C ^ 2) < d := by
    dsimp only [d, C]
    linarith only [hCoeff]
  have hd : 0 < d := (by norm_num only [C] : 0 < 4 / (9 * C ^ 2)).trans hmid
  have hLog : 8 ≤ Real.log n := (le_max_left _ _).trans hEntry
  have hS : 80 ≤ Real.log X := (le_max_left _ _).trans (spline_log_ge_entry hd hEntry)
  have hL : 0 < Real.log n := (by norm_num only : (0 : ℝ) < 8).trans_le hLog
  by_cases hu : UniformKorseltTriple n
  · apply uniform_with_factors hn ho hu
    intro p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr
    have hN := refined_spline_norm_ge_two
    have hN₀ := (by norm_num only : (0 : ℝ) ≤ 2).trans hN
    have hMass : (∫ u : ℝ, refinedSplineLinear u ^ 2) * C ≤ refinedAppendixMass := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (by norm_num only [C]) hN₀).trans
        refined_appendix_mass_certified.le
    have hX : 0 < X := mul_pos hd (sq_pos_of_pos hL)
    apply refined_spline_witness_of_norm_lower (C := C) (P := refinedMidPrimeSum hp hq hr X)
      (by norm_num only [C]) (by norm_num only) hN hCoeff hMass hEntry
    dsimp only
    intro hpass
    have hUpper := refined_mid_prime_upper_log51 hGRH hn ho hu hprod hp hq hr hX
      ((by norm_num only : (51 : ℝ) ≤ 80).trans hS) hpass refined_correlation_decay
      refined_correlation_pole_certified
    rw [refinedMidSignedError, ite_eq_right (by linarith only [hS]),
      max_eq_right (by linarith only [hS]), mul_zero, add_zero] at hUpper
    have hLower := refined_prime_lower_log53 hGRH.riemann hn ho hu hprod hp hq hr hX
      ((by norm_num only : (53 : ℝ) ≤ 80).trans hS) hpass
    rw [refinedMidEnvelopeError, refinedMidScalarA, div_mul_eq_mul_div, ← mul_assoc] at hLower
    exact ⟨by linarith only [hUpper], hLower⟩
  · obtain ⟨p, hp, hb, hf⟩ := quarter_nonuniform_log8 hn ho hc hu hGRH hLog
    have hQuarter : (1 / 4 : ℝ) < c :=
      (by norm_num only : (1 / 4 : ℝ) < 4 / (9 * (1.28285503593182889755 : ℝ) ^ 2)).trans
        hCoeff
    exact ⟨p, hp, hb.trans_lt (mul_lt_mul_of_pos_right hQuarter (sq_pos_of_pos hL)), hf⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
