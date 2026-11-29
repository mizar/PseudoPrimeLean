/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogPrefixes
public import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix466
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix466
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix466

/-! # All five factor classes at coefficient 0.21 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, every odd composite with logarithm in [8, 46.6] admits a
prime rejecting base at most 0.21 times the square of its logarithm. -/
public theorem bound_eight_to_466 : BoundOn (fun _ ↦ True) (21 / 100) 8 (233 / 5) := by
  exact
    BoundOn.all_types (semi_bound_eight_to_466.restrict le_rfl (by norm_num only))
      square_bound_eight_to_466 half_log_prefix_466.1 half_log_prefix_466.2
      uniform_bound_eight_to_466

/-- The least prime base rejecting an odd composite in the logarithmic
interval [8, 46.6] is bounded by 0.21 times its squared logarithm under GRH. -/
public theorem least_rejecting_prime_le_466 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ (233 / 5 : ℝ)) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (21 / 100 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_466 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
