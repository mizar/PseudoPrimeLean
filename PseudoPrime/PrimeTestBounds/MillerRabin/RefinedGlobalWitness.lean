/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFixedTail
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeLower
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleGammaBound
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCorrelationDecay
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineExactNorm
import PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianThroughMiddle
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The global Miller–Rabin witness bound from the remaining middle-interval estimates -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private lemma refined_global_middle_witness {n : ℕ} {P : ℝ} (hL : 245354 ≤ Real.log n)
    (hBounds :
      let X := 0.270061275890754 * Real.log n ^ 2
      let N := ∫ u : ℝ, refinedSplineLinear u ^ 2
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * N * Real.log n / 3 ∧
          refinedAppendixMass * Real.sqrt X - refinedMidFactor (Real.log X) ≤ P) :
    HasRejectingPrime n (0.270061275890754 * Real.log n ^ 2) := by
  let N := ∫ u : ℝ, refinedSplineLinear u ^ 2
  let A := N * (1.28285503593182889755 - 2 / (3 * Real.sqrt 0.270061275890754))
  have hN : 0 ≤ N := by
    rw [show N = _ from refined_spline_norm_exact]
    norm_num only
  have hconst : (1.28285503593182889755 : ℝ) ≤ 1.2828550359318288975508 := by norm_num only
  have hJ : 1.28285503593182889755 * N ≤ refinedAppendixMass :=
    (mul_le_mul_of_nonneg_right hconst hN).trans refined_appendix_mass_certified.le
  apply
    spline_witness_of_scaled_gap (d := 0.270061275890754) (A := A) (N := N) (J :=
      refinedAppendixMass) (P := P) (E :=
      refinedMidFactor (Real.log ((0.270061275890754 : ℝ) * Real.log n ^ 2))) (by norm_num only)
  · dsimp only [A]
    calc
      _ = 1.28285503593182889755 * N - 2 * N / (3 * Real.sqrt 0.270061275890754) := by ring
      _ ≤ _ := sub_le_sub_right hJ _
  · exact (by norm_num only : (0 : ℝ) < 245354).trans_le hL
  · dsimp only
    rw [mul_comm (refinedMidFactor _) (Real.exp _)]
    exact refined_mid_global_log_gap hL refined_spline_norm_exact
  · exact hBounds

private lemma refined_global_low_witness {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 245354) :
    HasRejectingPrime n (0.270061275890754 * Real.log n ^ 2) := by
  have hsq : (8 : ℝ) ^ 2 ≤ Real.log n ^ 2 := pow_le_pow_left₀ (by norm_num only) hL 2
  refine (witness_2699999999_to245354 hn ho hc hGRH hU).mono (max_le ?_ ?_)
  · exact
      (by norm_num only : (2 : ℝ) ≤ 0.270061275890754 * 8 ^ 2).trans
        (mul_le_mul_of_nonneg_left hsq (by norm_num only))
  · exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)

/-- For odd composites with `log n ≥ 8`, the strict global coefficient follows from GRH
and the signed prime-sum bounds for uniform Korselt triples in the middle interval.
The reflected Fourier certificate supplies the lower bound when `S ≥ 53`. -/
theorem refined_global_witness_of_middle {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n)
    (hBounds :
      let X := 0.270061275890754 * Real.log n ^ 2
      let S := Real.log X
      let N := ∫ u : ℝ, refinedSplineLinear u ^ 2
      UniformKorseltTriple n →
        245354 ≤ Real.log n →
          Real.log n < 10 ^ 25 →
            ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
              [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)],
              n = p * q * r →
                ∀ (hp : Odd p) (hq : Odd q) (hr : Odd r),
                  (∀ l : ℕ,
                      l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
                    let P := refinedMidPrimeSum hp hq hr X
                    P ≤ 2 * N * Real.log n / 3 + refinedMidSignedError S ∧
                      (S < 53 →
                        refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError S ≤ P)) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061275890754 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  rcases le_or_gt (10 ^ 25 : ℝ) (Real.log n) with hh | hh
  · exact refined_tail_strict_of_le hGRH hn ho hc hh (by norm_num only)
  suffices hw : HasRejectingPrime n (0.270061275890754 * Real.log n ^ 2)
    by
    have he : ((0.270061275890754 : ℚ) : ℝ) = 0.270061275890754 := by norm_num only
    rw [← he] at hw ⊢
    exact HasRejectingPrime.exists_strict_rat hn (by norm_num only) hw
  rcases le_or_gt (Real.log n) 245354 with hlow | hlow
  · exact refined_global_low_witness hGRH hn ho hc hL hlow
  by_cases hu : UniformKorseltTriple n
  · apply uniform_witness_from_factors hn ho hu
    intro p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr
    let X := (0.270061275890754 : ℝ) * Real.log n ^ 2
    let P := refinedMidPrimeSum hp hq hr X
    apply refined_global_middle_witness (P := P - refinedMidSignedError (Real.log X)) hlow.le
    dsimp only [X]
    intro hpass
    obtain ⟨hupper, hlower⟩ := hBounds hu hlow.le hh hprod hp hq hr hpass
    have hX : 0 < X :=
      mul_pos (by norm_num only) (sq_pos_of_pos ((by norm_num only : (0 : ℝ) < 245354).trans hlow))
    have hP : refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤ P := by
      rcases lt_or_ge (Real.log X) 53 with hS | hS
      · exact hlower hS
      exact refined_prime_lower_log53 hGRH.riemann hn ho hu hprod hp hq hr hX hS hpass
    rw [← refined_mid_errors_add]
    exact
      ⟨by
        dsimp only [P, X]; linarith only [hupper], by
        dsimp only [P, X] at hP ⊢; linarith only [hP]⟩
  · exact
      (show HasRejectingPrime n ((1 / 4 : ℝ) * Real.log n ^ 2) from
            quarter_nonuniform_log8 hn ho hc hu hGRH hL).mono
        (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))

/-- With GRH, the strict global coefficient reduces to the signed upper bound for
`S < 51` and the envelope lower bound for `S < 53` in the middle uniform case.
The weighted Gamma tail supplies the upper bound on the other side of 51. -/
theorem refined_global_witness_of_mid_bounds {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n)
    (hBounds :
      let X := 0.270061275890754 * Real.log n ^ 2
      let S := Real.log X
      let N := ∫ u : ℝ, refinedSplineLinear u ^ 2
      UniformKorseltTriple n →
        245354 ≤ Real.log n →
          Real.log n < 10 ^ 25 →
            ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
              [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)],
              n = p * q * r →
                ∀ (hp : Odd p) (hq : Odd q) (hr : Odd r),
                  (∀ l : ℕ,
                      l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
                    let P := refinedMidPrimeSum hp hq hr X
                    (S < 51 → P ≤ 2 * N * Real.log n / 3 + refinedMidSignedError S) ∧
                      (S < 53 →
                        refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError S ≤ P)) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061275890754 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  apply refined_global_witness_of_middle hGRH hn ho hc hL
  dsimp only
  intro hu hlow hhigh p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr hpass
  let X := (0.270061275890754 : ℝ) * Real.log n ^ 2
  obtain ⟨hupper, hlower⟩ := hBounds hu hlow hhigh hprod hp hq hr hpass
  refine ⟨?_, hlower⟩
  rcases lt_or_ge (Real.log X) 51 with hS | hS
  · exact hupper hS
  have hX : 0 < X := mul_pos (by norm_num only)
    (sq_pos_of_pos ((by norm_num only : (0 : ℝ) < 245354).trans_le hlow))
  exact refined_mid_prime_upper_log51 hGRH hn ho hu hprod hp hq hr hX hS hpass
    refined_correlation_decay refined_correlation_pole_certified

/-- Assuming GRH, the remaining upper input for the strict global coefficient
is the conductor, Gamma and mirror correction below the translated support
endpoint. The correlation overlap and its reciprocal Mangoldt error are certified. -/
theorem refined_global_witness_of_arch_bound {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n)
    (hBounds :
      let X := 0.270061275890754 * Real.log n ^ 2
      let S := Real.log X
      UniformKorseltTriple n →
        245354 ≤ Real.log n →
          Real.log n < 10 ^ 25 →
            ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
              [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)],
              n = p * q * r →
                ∀ (hp : Odd p) (hq : Odd q) (hr : Odd r),
                  (∀ l : ℕ,
                      l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
                    let P := refinedMidPrimeSum hp hq hr X
                    (S < 50 + 155 / 10 ^ 8 →
                      refinedMidArchCorrection hp hq hr n X ≤ refinedMidArchBudget S) ∧
                      (S < 53 →
                        refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError S ≤ P)) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061275890754 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  apply refined_global_witness_of_mid_bounds hGRH hn ho hc hL
  dsimp only
  intro hu hlow hhigh p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr hpass
  let X := (0.270061275890754 : ℝ) * Real.log n ^ 2
  obtain ⟨harch, hlower⟩ := hBounds hu hlow hhigh hprod hp hq hr hpass
  refine ⟨fun _ ↦ ?_, hlower⟩
  have hX : 0 < X := mul_pos (by norm_num only)
    (sq_pos_of_pos ((by norm_num only : (0 : ℝ) < 245354).trans_le hlow))
  rcases lt_or_ge (Real.log X) (50 + 155 / 10 ^ 8) with hs | hs
  · exact refined_mid_prime_upper_certified_mass hGRH hn ho hu hprod hp hq hr hX
      (refined_mid_log_ge (by norm_num only) hlow) hpass refined_correlation_decay
      refined_correlation_pole_certified (harch hs)
  exact refined_mid_prime_upper_past_support hGRH hn ho hu hprod hp hq hr hX hs hpass
    refined_correlation_decay refined_correlation_pole_certified

/-- Under GRH, the global witness bound follows from the upper correction
below cutoff 28.251 and the prime-sum lower bound below the translated
right support endpoint. Spatial estimates supply the remaining bounds. -/
theorem refined_global_witness_of_low_bounds {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n)
    (hBounds :
      let X := 0.270061275890754 * Real.log n ^ 2
      let S := Real.log X
      UniformKorseltTriple n →
        245354 ≤ Real.log n →
          Real.log n < 10 ^ 25 →
            ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
              [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)],
              n = p * q * r →
                ∀ (hp : Odd p) (hq : Odd q) (hr : Odd r),
                  (∀ l : ℕ,
                      l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
                    let P := refinedMidPrimeSum hp hq hr X
                    (S < 28.251 →
                      refinedMidArchCorrection hp hq hr n X ≤ refinedMidArchBudget S) ∧
                      (S < 50 + 155 / 10 ^ 8 →
                        refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError S ≤ P)) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061275890754 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  apply refined_global_witness_of_arch_bound hGRH hn ho hc hL
  dsimp only
  intro hu hlow hhigh p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr hpass
  obtain ⟨harch, hlower⟩ := hBounds hu hlow hhigh hprod hp hq hr hpass
  let X := (0.270061275890754 : ℝ) * Real.log n ^ 2
  have hL' : 0 < Real.log n := (by norm_num only : (0 : ℝ) < 245354).trans_le hlow
  have hX : 0 < X := mul_pos (by norm_num only) (sq_pos_of_pos hL')
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rcases lt_or_ge (Real.log X) 28.251 with hs | hs
    · exact harch hs
    exact refined_mid_arch_of_gamma hn ho hu hprod hp hq hr rfl
      hL' (by norm_num only) hs hpass (refined_mid_gamma_le hs refined_correlation_decay)
  · rcases lt_or_ge (Real.log X) (50 + 155 / 10 ^ 8) with hs | hs
    · exact hlower hs
    exact refined_prime_lower_at_support hGRH.riemann hn ho hu hprod hp hq hr hX hs hpass

end PseudoPrime.PrimeTestBounds.MillerRabin
