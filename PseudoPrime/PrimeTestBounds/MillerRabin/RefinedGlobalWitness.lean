/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFixedTail
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeLower
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
public import PseudoPrime.PrimeTestBounds.MillerRabin.RejectingPrimeStrict
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleGammaBound
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCorrelationDecay
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineExactNorm
import PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianThroughMiddle
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeLogSquareBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The global Miller–Rabin witness bound from the remaining middle-interval estimates -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private lemma refined_global_low_witness {n : ℕ} {c : ℝ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 245354) (hc' : 0.270061 ≤ c) :
    HasRejectingPrime n (c * Real.log n ^ 2) := by
  have hsq : (8 : ℝ) ^ 2 ≤ Real.log n ^ 2 := pow_le_pow_left₀ (by norm_num only) hL 2
  refine (witness_2699999999_to245354 hn ho hc hGRH hU).mono (max_le ?_ ?_)
  · exact
      ((by norm_num only : (2 : ℝ) ≤ 0.270061 * 8 ^ 2).trans
            (mul_le_mul_of_nonneg_left hsq (by norm_num only))).trans
        (mul_le_mul_of_nonneg_right hc' (sq_nonneg _))
  · exact
      mul_le_mul_of_nonneg_right ((by norm_num only : (0.2699999999 : ℝ) ≤ 0.270061).trans hc')
        (sq_nonneg _)

/-- For coefficients at least `0.270061`, the low signed comparison
supplies a prime witness when the input logarithm is at least `245354`
and the logarithm of the witness cutoff is at most `28.251`. -/
theorem refined_witness_of_low_cutoff {n : ℕ} {c : ℝ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hCoeff : 0.270061 ≤ c) (hL : 245354 ≤ Real.log n)
    (hU : Real.log (c * Real.log n ^ 2) ≤ 28.251) : HasRejectingPrime n (c * Real.log n ^ 2) := by
  have hL₀ : 0 < Real.log n := (by norm_num only : (0 : ℝ) < 245354).trans_le hL
  by_cases hu : UniformKorseltTriple n
  · apply uniform_witness_from_factors hn ho hu
    intro p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr
    let X := c * Real.log n ^ 2
    let S := Real.log X
    let N := ∫ u : ℝ, refinedSplineLinear u ^ 2
    let C : ℝ := 1.28285503593182889755
    let E := refinedMidEnvelopeError S
    let V := 1 + 3 * (S - 23)
    let P := refinedMidPrimeSum hp hq hr X + E + V
    have hS : 23 ≤ S := refined_mid_log_ge hCoeff hL
    have hc₀ : 0 < c := (by norm_num only : (0 : ℝ) < 0.270061).trans_le hCoeff
    have hX : 0 < X := mul_pos hc₀ (sq_pos_of_pos hL₀)
    have hNorm : 0 ≤ N ∧ N ≤ 2.2 := by
      rw [show N = _ from refined_spline_norm_exact]
      exact ⟨by norm_num only, by norm_num only⟩
    have hMass : C * N ≤ refinedAppendixMass :=
      (mul_le_mul_of_nonneg_right (by norm_num only [C]) hNorm.1).trans
        refined_appendix_mass_certified.le
    have hMargin :
      N * (C - 2 / (3 * Real.sqrt c)) ≤ refinedAppendixMass - 2 * N / (3 * Real.sqrt c) := by
      rw [mul_sub, ← mul_div_assoc, mul_comm N 2, mul_comm N C]
      exact sub_le_sub_right hMass _
    refine
      spline_witness_of_scaled_gap (P := P) (E := -0.999 - 3 * (S - 23)) hc₀ hMargin hL₀
        (refined_mid_low_tight_gap hS hU hCoeff hNorm.1 hNorm.2) ?_
    dsimp only
    intro hpass
    have hUpper :=
      refined_mid_prime_upper_low_tight hGRH hn ho hu hprod hp hq hr rfl hL₀
        ((by norm_num only : (0.2699 : ℝ) ≤ 0.270061).trans hCoeff) hS hU hpass
        refined_correlation_decay refined_correlation_pole_certified
    have hLower := refined_prime_lower_log23_tight hGRH.riemann hn ho hu hprod hp hq hr hX hS hpass
    dsimp only [P, E, V, N, S, X]
    exact ⟨by linarith only [hUpper], by linarith only [hLower]⟩
  · have hLog : (8 : ℝ) ≤ Real.log n := (by norm_num only : (8 : ℝ) ≤ 245354).trans hL
    exact
      (show HasRejectingPrime n ((1 / 4 : ℝ) * Real.log n ^ 2) from
            quarter_nonuniform_log8 hn ho hc hu hGRH hLog).mono
        (mul_le_mul_of_nonneg_right ((by norm_num only : (1 / 4 : ℝ) ≤ 0.270061).trans hCoeff)
          (sq_nonneg _))

/-- A scalar gap and the two signed prime-sum bounds give a witness in the
uniform case. Non-uniform inputs use the quarter-square bound. -/
private theorem refined_witness_high_from_bounds {n : ℕ} {c D E : ℝ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hCoeff : 0.270061 ≤ c) (hL : 8 ≤ Real.log n)
    (hGap :
      let S := Real.log (c * Real.log n ^ 2)
      Real.exp (-S / 2) * (D + E) <
        (∫ u : ℝ, refinedSplineLinear u ^ 2) * (1.28285503593182889755 - 2 / (3 * Real.sqrt c)))
    (hBounds :
      let X := c * Real.log n ^ 2
      UniformKorseltTriple n →
        ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
          [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)],
          n = p * q * r →
            ∀ (hp : Odd p) (hq : Odd q) (hr : Odd r),
              (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
                refinedMidPrimeSum hp hq hr X ≤
                    2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 + D ∧
                  refinedAppendixMass * Real.sqrt X - E ≤ refinedMidPrimeSum hp hq hr X) :
    HasRejectingPrime n (c * Real.log n ^ 2) := by
  by_cases hu : UniformKorseltTriple n
  · apply uniform_witness_from_factors hn ho hu
    intro p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr
    let X := c * Real.log n ^ 2
    let N := ∫ u : ℝ, refinedSplineLinear u ^ 2
    let C : ℝ := 1.28285503593182889755
    have hc₀ : 0 < c := (by norm_num only : (0 : ℝ) < 0.270061).trans_le hCoeff
    have hLog : 0 < Real.log n := (by norm_num only : (0 : ℝ) < 8).trans_le hL
    have hN : 0 ≤ N := by
      rw [show N = _ from refined_spline_norm_exact]; norm_num only
    have hMass : C * N ≤ refinedAppendixMass :=
      (mul_le_mul_of_nonneg_right (by norm_num only [C]) hN).trans
        refined_appendix_mass_certified.le
    have hMargin :
      N * (C - 2 / (3 * Real.sqrt c)) ≤ refinedAppendixMass - 2 * N / (3 * Real.sqrt c) := by
      rw [mul_sub, ← mul_div_assoc, mul_comm N 2, mul_comm N C]
      exact sub_le_sub_right hMass _
    refine
      spline_witness_of_scaled_gap (N := N) (J := refinedAppendixMass) (P :=
        refinedMidPrimeSum hp hq hr X - D) (E := D + E) hc₀ hMargin hLog ?_ ?_
    · exact (mul_comm _ _).trans_lt hGap
    · dsimp only
      intro hpass
      obtain ⟨hUpper, hLower⟩ := hBounds hu hprod hp hq hr hpass
      exact ⟨by linarith only [hUpper], by linarith only [hLower]⟩
  · have hw : HasRejectingPrime n ((1 / 4 : ℝ) * Real.log n ^ 2) :=
      quarter_nonuniform_log8 hn ho hc hu hGRH hL
    exact
      hw.mono
        (mul_le_mul_of_nonneg_right ((by norm_num only : (1 / 4 : ℝ) ≤ 0.270061).trans hCoeff)
          (sq_nonneg _))

/-- Combine the standard high-cutoff upper bound with a supplied signed
lower bound and the corresponding scalar gap. -/
private theorem refined_witness_high_of_lower {n : ℕ} {c E : ℝ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hCoeff : 0.270061 ≤ c) (hL : 8 ≤ Real.log n)
    (hS : 28.251 ≤ Real.log (c * Real.log n ^ 2))
    (hGap :
      let S := Real.log (c * Real.log n ^ 2)
      Real.exp (-S / 2) * (refinedMidSignedError S + E) <
        (∫ u : ℝ, refinedSplineLinear u ^ 2) * (1.28285503593182889755 - 2 / (3 * Real.sqrt c)))
    (hLower :
      let X := c * Real.log n ^ 2
      UniformKorseltTriple n →
        ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
          [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)],
          n = p * q * r →
            ∀ (hp : Odd p) (hq : Odd q) (hr : Odd r),
              (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
                refinedAppendixMass * Real.sqrt X - E ≤ refinedMidPrimeSum hp hq hr X) :
    HasRejectingPrime n (c * Real.log n ^ 2) := by
  apply refined_witness_high_from_bounds hGRH hn ho hc hCoeff hL hGap
  intro X hu p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr hpass
  have hLog : 0 < Real.log n := (by norm_num only : (0 : ℝ) < 8).trans_le hL
  have hX : 0 < X :=
    mul_pos ((by norm_num only : (0 : ℝ) < 0.270061).trans_le hCoeff) (sq_pos_of_pos hLog)
  have hArch :=
    refined_mid_arch_of_gamma hn ho hu hprod hp hq hr rfl hLog
      ((by norm_num only : (0.2699 : ℝ) ≤ 0.270061).trans hCoeff) hS hpass
      (refined_mid_gamma_le hS refined_correlation_decay)
  exact
    ⟨refined_mid_prime_upper_certified_mass hGRH hn ho hu hprod hp hq hr hX
        ((by norm_num only : (23 : ℝ) ≤ 28.251).trans hS) hpass refined_correlation_decay
        refined_correlation_pole_certified hArch,
      hLower hu hprod hp hq hr hpass⟩

/-- Under GRH, a scalar gap at the actual cutoff supplies the strict rational
witness bound. The low range uses the certified affine saving, while the
upper range uses the certified signed prime sums and the given gap. -/
private theorem refined_witness_of_cutoff_gap {n : ℕ} {c : ℚ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hCoeff : (0.270061 : ℝ) ≤ c) (hL : 8 ≤ Real.log n)
    (hGap :
      let S := Real.log ((c : ℝ) * Real.log n ^ 2)
      28.251 ≤ S →
        Real.exp (-S / 2) * refinedMidFactor S <
          (∫ u : ℝ, refinedSplineLinear u ^ 2) * (1.28285503593182889755 - 2 / (3 * Real.sqrt c))) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hc₀ : (0 : ℝ) < c := (by norm_num only : (0 : ℝ) < 0.270061).trans_le hCoeff
  apply HasRejectingPrime.exists_strict_rat hn (Rat.cast_ne_zero.mp hc₀.ne')
  rcases le_or_gt (Real.log n) 245354 with hLow | hLow
  · exact refined_global_low_witness hGRH hn ho hc hL hLow hCoeff
  let X := (c : ℝ) * Real.log n ^ 2
  let S := Real.log X
  rcases le_or_gt S 28.251 with hLowS | hLowS
  · exact refined_witness_of_low_cutoff hGRH hn ho hc hCoeff hLow.le hLowS
  apply
    refined_witness_high_of_lower (E := refinedMidEnvelopeError S) hGRH hn ho hc hCoeff hL hLowS.le
  · dsimp only
    rw [refined_mid_errors_add]
    exact hGap hLowS.le
  · intro X hu p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr hpass
    have hLog : 0 < Real.log n := (by norm_num only : (0 : ℝ) < 8).trans_le hL
    exact
      refined_prime_lower_log28 hGRH.riemann hn ho hu hprod hp hq hr
        (mul_pos hc₀ (sq_pos_of_pos hLog)) hLowS.le hpass

/-- Under GRH, a scalar comparison at an endpoint before the peak proves
the strict rational witness bound throughout `8 ≤ log n ≤ U`. The low
range is supplied separately by the certified affine saving. -/
theorem refined_witness_through_endpoint {n : ℕ} {c : ℚ} {U : ℝ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hCoeff : (0.270061 : ℝ) ≤ c) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ U)
    (hPeak : Real.log ((c : ℝ) * U ^ 2) ≤ 57.1124)
    (hGap :
      let T := Real.log ((c : ℝ) * U ^ 2)
      Real.exp (-T / 2) * refinedMidFactor T <
        (∫ u : ℝ, refinedSplineLinear u ^ 2) * (1.28285503593182889755 - 2 / (3 * Real.sqrt c))) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  apply refined_witness_of_cutoff_gap hGRH hn ho hc hCoeff hL
  intro S hS
  have hc₀ : (0 : ℝ) < c := (by norm_num only : (0 : ℝ) < 0.270061).trans_le hCoeff
  have hLog : 0 < Real.log n := (by norm_num only : (0 : ℝ) < 8).trans_le hL
  have hST :=
    Real.log_le_log (mul_pos hc₀ (sq_pos_of_pos hLog))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog.le hU 2) hc₀.le)
  exact (refined_mid_before_peak ⟨hS, hST.trans hPeak⟩ ⟨hS.trans hST, hPeak⟩ hST).trans_lt hGap

end PseudoPrime.PrimeTestBounds.MillerRabin
