/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CompactPairBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.CompactPairBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianPairCharacterData
import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticTripleConductors
import Mathlib.Data.Nat.Factorization.PrimePow

/-! # Signed compact tests for uniform Korselt triples -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Three times the guaranteed weight of a prime power with base at most X,
or its worst contribution over the possible traces otherwise. The factor
of three clears the denominator of the pair average in the explicit formula. -/
noncomputable def signedPairMass (f : ℝ → ℝ) (X : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range N,
    let w := 2 * (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * f (Real.log m)
    if (m.minFac : ℝ) ≤ X then 3 * w else min (3 * w) (-w)

/-- For a trace between negative one third and one, the worst possible
multiple of a signed weight occurs at one of the two endpoints. -/
private theorem signed_trace_le {t : ℝ} (h : -1 / 3 ≤ t ∧ t ≤ 1) (w : ℝ) :
    min (3 * w) (-w) ≤ 3 * (w * t) := by
  rcases le_total 0 w with hw | hw
  · exact (min_le_right _ _).trans (by linarith only [mul_le_mul_of_nonneg_left h.1 hw])
  exact (min_le_left _ _).trans (by linarith only [mul_le_mul_of_nonpos_left h.2 hw])

/-- Under GRH a normalized even compact test with nonnegative Fourier transform
gives a rejecting prime for a uniform triple when its signed mass exceeds twice
the logarithm plus three gamma contributions. Apply the paired explicit formula
and bound each unknown prime power by the worse of the two signed endpoints. -/
theorem uniform_witness_of_signed_mass {n N : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {f : ℝ → ℝ} (he : Function.Even f) (hc : Continuous f) (hs : HasCompactSupport f) (h0 : f 0 = 1)
    {R K X : ℝ} (hR : ∀ x, R < |x| → f x = 0)
    (htail : ∀ m : ℕ, N ≤ m → f (Real.log m) = 0) (hK : 0 ≤ K)
    (hF : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2))
    (hpos : ∀ t, 0 ≤ (splineAngularFourier f t).re)
    (hmass : 2 * Real.log n + 3 * compactEvenGamma f < signedPairMass f X N) :
    HasRejectingPrime n X := by
  classical
  let W (m : ℕ) := 2 * (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * f (Real.log m)
  by_contra hno
  have hpass (l : ℕ) (hl : l.Prime) (hlx : (l : ℝ) ≤ X) :
    PrimeTest.StrongMillerRabinPass n (l : ZMod n) :=
    Classical.byContradiction fun hf ↦ hno ⟨l, hl, hlx, hf⟩
  refine
    uniform_with_factors hn ho hu (P := False) fun {p q r} _ _ _ _ _ _ _ _ _ _ hprod hp hq hr ↦ ?_
  obtain ⟨_, _, _, _, _, _, hsmall⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hupper := compact_pair_arith_le hn ho hu hprod hp hq hr hGRH he hc hs hR hK hF hpos hpass
  rw [tsum_eq_sum (s := Finset.range N)
      (fun m hm ↦ by
        rw [htail m (Nat.le_of_not_gt fun h ↦ hm (Finset.mem_range.mpr h)), mul_zero, mul_zero]),
    h0, mul_one] at hupper
  have hcompare :
    signedPairMass f X N ≤
      ∑ m ∈ Finset.range N,
        3 * (2 * ((ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          (splinePairTrace hp hq hr m * f (Real.log m)))) := by
    unfold signedPairMass
    apply Finset.sum_le_sum
    intro m _
    change (if (m.minFac : ℝ) ≤ X then 3 * W m else min (3 * W m) (-W m)) ≤ _
    by_cases hm : ArithmeticFunction.vonMangoldt m = 0
    · simp only [W, hm, zero_div, mul_zero, zero_mul, neg_zero, min_self, ite_self, le_refl]
    by_cases hcut : (m.minFac : ℝ) ≤ X
    · have hpow := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hm
      rw [ite_eq_left hcut,
        trace_one_of_minFac hp hq hr hpow (hsmall _ (Nat.minFac_prime hpow.ne_one) hcut)]
      dsimp only [W]
      exact le_of_eq (by ring)
    · rw [ite_eq_right hcut]
      refine (signed_trace_le (spline_pair_trace_bounds hp hq hr m) (W m)).trans ?_
      dsimp only [W]
      exact le_of_eq (by ring)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hcompare
  linarith only [hcompare, hupper, hmass]

end PseudoPrime.PrimeTestBounds.MillerRabin
