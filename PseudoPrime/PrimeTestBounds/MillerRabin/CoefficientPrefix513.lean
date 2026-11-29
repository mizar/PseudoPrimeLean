/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogPrefixes
public import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSquarePrefix513
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix513

/-! # Coefficient 0.249 for all five factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH an odd composite with logarithm in [8, 513] has a prime
rejecting base bounded by 0.249 times the squared logarithm. -/
public theorem bound_eight_to_513 : BoundOn (fun _ ↦ True) (249 / 1000) 8 513 := by
  exact
    BoundOn.all_types semi_bound_eight_to_513 square_bound_eight_to_513 half_log_prefix_513.1
      half_log_prefix_513.2 uniform_bound_eight_to_513

/-- Under GRH the least prime rejecting base for an odd composite with
logarithm in [8, 513] satisfies the coefficient 0.249 bound. -/
public theorem least_rejecting_prime_le_513 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ 513) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (249 / 1000 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_513 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
