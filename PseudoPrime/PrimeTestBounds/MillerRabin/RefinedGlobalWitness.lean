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
import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeLogSquareBounds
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
          refinedAppendixMass * Real.sqrt X - max 0 (refinedMidFactor (Real.log X)) ≤ P) :
    HasRejectingPrime n (0.270061275890754 * Real.log n ^ 2) := by
  let N := ∫ u : ℝ, refinedSplineLinear u ^ 2
  let A := N * (1.28285503593182889755 - 2 / (3 * Real.sqrt 0.270061275890754))
  have hN : 0 ≤ N := by
    rw [show N = _ from refined_spline_norm_exact]
    norm_num only
  have hconst : (1.28285503593182889755 : ℝ) ≤ 1.2828550359318288975508 := by norm_num only
  have hJ : 1.28285503593182889755 * N ≤ refinedAppendixMass :=
    (mul_le_mul_of_nonneg_right hconst hN).trans refined_appendix_mass_certified.le
  have hA : 0 < A := by
    have hN₀ : 0 < N := by
      rw [show N = _ from refined_spline_norm_exact]; norm_num only
    have hroot : (0.51967420167904621509092024155 : ℝ) ≤ Real.sqrt 0.270061275890754 :=
      (Real.le_sqrt (by norm_num only) (by norm_num only)).mpr (by norm_num only)
    have hcut :
      (2 : ℝ) / (3 * Real.sqrt 0.270061275890754) ≤ 2 / (3 * 0.51967420167904621509092024155) :=
      div_le_div_of_nonneg_left (by norm_num only) (by norm_num only)
        (mul_le_mul_of_nonneg_left hroot (by norm_num only))
    exact mul_pos hN₀ (sub_pos.mpr (hcut.trans_lt (by norm_num only)))
  apply
    spline_witness_of_scaled_gap (d := 0.270061275890754) (A := A) (N := N) (J :=
      refinedAppendixMass) (P := P) (E :=
      max 0 (refinedMidFactor (Real.log ((0.270061275890754 : ℝ) * Real.log n ^ 2))))
      (by norm_num only)
  · dsimp only [A]
    calc
      _ = 1.28285503593182889755 * N - 2 * N / (3 * Real.sqrt 0.270061275890754) := by ring
      _ ≤ _ := sub_le_sub_right hJ _
  · exact (by norm_num only : (0 : ℝ) < 245354).trans_le hL
  · dsimp only
    rw [mul_comm (max 0 _) (Real.exp _), mul_max_of_nonneg _ _ (Real.exp_nonneg _), mul_zero]
    exact max_lt hA (refined_mid_global_log_gap hL refined_spline_norm_exact)
  · exact hBounds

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

/-- Assemble the global witness from middle-range prime sums minus a
specified cutoff-dependent correction. -/
private theorem refined_global_witness_with_credit {n : ℕ} (credit : ℝ → ℝ)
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
                    P - credit S ≤ 2 * N * Real.log n / 3 ∧
                      refinedAppendixMass * Real.sqrt X - max 0 (refinedMidFactor S) ≤
                        P - credit S) :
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
  · exact refined_global_low_witness hGRH hn ho hc hL hlow (by norm_num only)
  by_cases hu : UniformKorseltTriple n
  · apply uniform_witness_from_factors hn ho hu
    intro p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr
    let X := (0.270061275890754 : ℝ) * Real.log n ^ 2
    let P := refinedMidPrimeSum hp hq hr X
    apply refined_global_middle_witness (P := P - credit (Real.log X)) hlow.le
    dsimp only [X, P]
    intro hpass
    exact hBounds hu hlow.le hh hprod hp hq hr hpass
  · exact
      (show HasRejectingPrime n ((1 / 4 : ℝ) * Real.log n ^ 2) from
            quarter_nonuniform_log8 hn ho hc hu hGRH hL).mono
        (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))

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
  apply refined_global_witness_with_credit refinedMidSignedError hGRH hn ho hc hL
  dsimp only
  intro hu hlow hhigh p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr hpass
  let X := (0.270061275890754 : ℝ) * Real.log n ^ 2
  let S := Real.log X
  obtain ⟨hupper, hlower⟩ := hBounds hu hlow hhigh hprod hp hq hr hpass
  refine ⟨by linarith only [hupper], ?_⟩
  have hX : 0 < X :=
    mul_pos (by norm_num only) (sq_pos_of_pos ((by norm_num only : (0 : ℝ) < 245354).trans_le hlow))
  have hP :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError S ≤
      refinedMidPrimeSum hp hq hr X := by
    rcases lt_or_ge S 53 with hS | hS
    · exact hlower hS
    exact refined_prime_lower_log53 hGRH.riemann hn ho hu hprod hp hq hr hX hS hpass
  have hE := refined_mid_errors_add S
  have hM : refinedMidFactor S ≤ max 0 (refinedMidFactor S) := le_max_right _ _
  change
    refinedAppendixMass * Real.sqrt X - max 0 (refinedMidFactor S) ≤
      refinedMidPrimeSum hp hq hr X - refinedMidSignedError S
  linarith only [hP, hE, hM]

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
  have hX : 0 < X :=
    mul_pos (by norm_num only) (sq_pos_of_pos ((by norm_num only : (0 : ℝ) < 245354).trans_le hlow))
  exact
    refined_mid_prime_upper_log51 hGRH hn ho hu hprod hp hq hr hX hS hpass refined_correlation_decay
      refined_correlation_pole_certified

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
  have hX : 0 < X :=
    mul_pos (by norm_num only) (sq_pos_of_pos ((by norm_num only : (0 : ℝ) < 245354).trans_le hlow))
  rcases lt_or_ge (Real.log X) (50 + 155 / 10 ^ 8) with hs | hs
  · exact
      refined_mid_prime_upper_certified_mass hGRH hn ho hu hprod hp hq hr hX
        (refined_mid_log_ge (by norm_num only) hlow) hpass refined_correlation_decay
        refined_correlation_pole_certified (harch hs)
  exact
    refined_mid_prime_upper_past_support hGRH hn ho hu hprod hp hq hr hX hs hpass
      refined_correlation_decay refined_correlation_pole_certified

/-- Under GRH, the global witness bound follows from the prime-sum lower
bound below cutoff 28.251. The signed upper bound is certified throughout. -/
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
                    S < 28.251 →
                      refinedAppendixMass * Real.sqrt X - (refinedMidEnvelopeError S + 0.5) ≤ P) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061275890754 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  apply
    refined_global_witness_with_credit
      (fun S ↦ if S < 28.251 then -(refinedMidEnvelopeError S + 0.5) else refinedMidSignedError S)
      hGRH hn ho hc hL
  dsimp only
  intro hu hlow hhigh p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr hpass
  let X := (0.270061275890754 : ℝ) * Real.log n ^ 2
  let S := Real.log X
  let P := refinedMidPrimeSum hp hq hr X
  have hL' : 0 < Real.log n := (by norm_num only : (0 : ℝ) < 245354).trans_le hlow
  have hX : 0 < X := mul_pos (by norm_num only) (sq_pos_of_pos hL')
  have hS : 23 ≤ S := refined_mid_log_ge (by norm_num only) hlow
  change
    P - (if S < 28.251 then -(refinedMidEnvelopeError S + 0.5) else refinedMidSignedError S) ≤ _ ∧
      refinedAppendixMass * Real.sqrt X - max 0 (refinedMidFactor S) ≤
        P - (if S < 28.251 then -(refinedMidEnvelopeError S + 0.5) else refinedMidSignedError S)
  rcases lt_or_ge S 28.251 with hs | hs
  · rw [ite_eq_left hs]
    have hUpper :=
      refined_mid_prime_upper_low hGRH hn ho hu hprod hp hq hr rfl hL' (by norm_num only) hS hs.le
        hpass refined_correlation_decay refined_correlation_pole_certified
    have hLower := hBounds hu hlow hhigh hprod hp hq hr hpass hs
    have hM : 0 ≤ max 0 (refinedMidFactor S) := le_max_left _ _
    dsimp only [P, S, X] at hM ⊢
    exact ⟨by linarith only [hUpper], by linarith only [hLower, hM]⟩
  rw [ite_eq_right (not_lt.mpr hs)]
  have harch :=
    refined_mid_arch_of_gamma hn ho hu hprod hp hq hr rfl hL' (by norm_num only) hs hpass
      (refined_mid_gamma_le hs refined_correlation_decay)
  have hUpper :=
    refined_mid_prime_upper_certified_mass hGRH hn ho hu hprod hp hq hr hX hS hpass
      refined_correlation_decay refined_correlation_pole_certified harch
  have hLower := refined_prime_lower_log28 hGRH.riemann hn ho hu hprod hp hq hr hX hs hpass
  have hE := refined_mid_errors_add S
  have hM : refinedMidFactor S ≤ max 0 (refinedMidFactor S) := le_max_right _ _
  exact ⟨by linarith only [hUpper], by linarith only [hLower, hE, hM]⟩

/-- Under GRH, every odd composite integer with logarithm at least eight
has a prime strong Miller–Rabin witness strictly below
`0.270061275890754 * (Real.log n) ^ 2`. The all-type comparison uses the
certified signed prime-sum bounds on the middle uniform-triple range. -/
theorem refined_global_witness {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061275890754 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  apply refined_global_witness_of_low_bounds hGRH hn ho hc hL
  intro X S hu hlow _ p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr hpass P _
  have hLog : 0 < Real.log n := (by norm_num only : (0 : ℝ) < 245354).trans_le hlow
  exact
    refined_prime_lower_log23 hGRH.riemann hn ho hu hprod hp hq hr (X := X)
      (mul_pos (by norm_num only) (sq_pos_of_pos hLog)) (refined_mid_log_ge (by norm_num only) hlow)
      hpass

/-- The least rejecting prime satisfies the strict global cutoff under GRH.
Its minimality places it below the prime furnished by the global comparison. -/
theorem exists_least_refined_global {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) < 0.270061275890754 * Real.log n ^ 2 ∧
        ∀ q : ℕ, q.Prime → ¬PrimeTest.StrongMillerRabinPass n (q : ZMod n) → p ≤ q := by
  obtain ⟨q, hq, hb, hqFail⟩ := refined_global_witness hGRH hn ho hc hL
  obtain ⟨p, hp, hpFail, _, hmin⟩ := HasRejectingPrime.exists_least ⟨q, hq, hb.le, hqFail⟩
  exact ⟨p, hp, hpFail, (Nat.cast_le.mpr (hmin q hq hqFail)).trans_lt hb, hmin⟩

/-- Under GRH and at logarithm at least eight, passing the strong test for
every prime base up to the global cutoff is equivalent to primality.
Prime acceptance follows because this cutoff is below the squared logarithm. -/
theorem refined_global_prime_criterion {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hL : 8 ≤ Real.log n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ 0.270061275890754 * Real.log n ^ 2 →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  constructor
  · intro hpass
    by_contra hc
    obtain ⟨p, hp, hb, hFail⟩ := refined_global_witness hGRH hn ho hc hL
    exact hFail (hpass p hp hb.le)
  · intro hnPrime p hp hb
    by_contra hFail
    have hcut : (p : ℝ) ≤ Real.log n ^ 2 :=
      hb.trans (mul_le_of_le_one_left (sq_nonneg (Real.log n)) (by norm_num only))
    exact
      no_prime_millerRabin_witness_le_log_sq_of_prime ho hnPrime
        ⟨p, hp, hcut, PrimeTest.not_strongMillerRabinPass_iff.mp hFail⟩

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

/-- A one-sided Chebyshev bound at the cutoff and a scalar gap give a
rejecting prime above logarithmic cutoff 28.251 under GRH. The sharper
conductor budget is combined with the supplied Chebyshev deficit. -/
theorem refined_witness_high_of_psi {n : ℕ} {c B : ℝ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hCoeff : 0.270061 ≤ c) (hL : 8 ≤ Real.log n) (hB : 0 ≤ B)
    (hS : 28.251 ≤ Real.log (c * Real.log n ^ 2))
    (hpsi :
      let X := c * Real.log n ^ 2;
      X - B * Real.sqrt X ≤ Chebyshev.psi X)
    (hGap :
      let S := Real.log (c * Real.log n ^ 2)
      Real.exp (-S / 2) *
          ((-153.949 + 3.164 * max (50 - S) 0) + (0.38 + 156 * Real.exp (-S / 2) + 1.371 * B)) <
        (∫ u : ℝ, refinedSplineLinear u ^ 2) * (1.28285503593182889755 - 2 / (3 * Real.sqrt c))) :
    HasRejectingPrime n (c * Real.log n ^ 2) := by
  apply refined_witness_high_from_bounds hGRH hn ho hc hCoeff hL hGap
  intro X hu p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr hpass
  have hLog : 0 < Real.log n := (by norm_num only : (0 : ℝ) < 8).trans_le hL
  have hX : 0 < X :=
    mul_pos ((by norm_num only : (0 : ℝ) < 0.270061).trans_le hCoeff) (sq_pos_of_pos hLog)
  refine
    ⟨?_, refined_prime_lower_log28_of_psi hGRH.riemann hn ho hu hprod hp hq hr hX hS hB hpsi hpass⟩
  have hUpper :=
    refined_mid_prime_upper_high_sharp hGRH hn ho hu hprod hp hq hr rfl hLog
      ((by norm_num only : (0.2699 : ℝ) ≤ 0.270061).trans hCoeff) hS hpass refined_correlation_decay
      refined_correlation_pole_certified (refined_mid_gamma_le hS refined_correlation_decay)
  linarith only [hUpper]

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

/-- Under GRH, every odd composite with log at least eight has a prime
Miller–Rabin witness strictly below `0.2700612758907526 * (log n)^2`.
The same signed prime sums apply, with a smaller rational cutoff certified
against the existing uniform scalar upper bound. -/
theorem refined_global_witness_2700612758907526 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612758907526 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.2700612758907526 : ℚ) : ℝ) = 0.2700612758907526 := by norm_num only
  rw [← hcast]
  apply
    refined_witness_of_cutoff_gap hGRH hn ho hc
      (by
        rw [hcast]; norm_num only)
      hL
  rw [hcast]
  intro S hS
  refine (refined_mid_scalar_lt ((by norm_num only : (23 : ℝ) ≤ 28.251).trans hS)).trans ?_
  have hroot : (0.519674201679044868093132 : ℝ) ≤ Real.sqrt 0.2700612758907526 :=
    (Real.le_sqrt (by norm_num only) (by norm_num only)).mpr (by norm_num only)
  have hdiv : (2 : ℝ) / (3 * Real.sqrt 0.2700612758907526) ≤ 2 / (3 * 0.519674201679044868093132) :=
    div_le_div_of_nonneg_left (by norm_num only) (by norm_num only)
      (mul_le_mul_of_nonneg_left hroot (by norm_num only))
  rw [refined_spline_norm_exact]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv _) (by norm_num only))
  norm_num only

end PseudoPrime.PrimeTestBounds.MillerRabin
