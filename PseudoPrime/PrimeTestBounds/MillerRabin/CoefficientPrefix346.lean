/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogPrefixes
public import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix346
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix346
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix346

/-! # Coefficients 0.18 and 0.20 for all five factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, the five factor classes give a rejecting prime bounded by
coefficient 0.18 times the squared logarithm throughout [8, 30.6]. -/
public theorem bound_eight_to_306 : BoundOn (fun _ ↦ True) (9 / 50) 8 (153 / 5) := by
  exact
    BoundOn.all_types
      ((semi_bound_eight_to_306.weaken (by norm_num only)).restrict le_rfl (by norm_num only))
      square_bound_eight_to_306 half_log_prefix_306.1 half_log_prefix_306.2
      uniform_bound_eight_to_306

/-- On [8, 30.6] under GRH, the least rejecting prime for any odd
composite is bounded by coefficient 0.18 times the squared logarithm. -/
public theorem least_rejecting_prime_le_306 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ (153 / 5 : ℝ)) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (9 / 50 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_306 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

/-- Under GRH, the five factor classes give a rejecting prime bounded by
coefficient 0.20 times the squared logarithm throughout [8, 34.6]. -/
public theorem bound_eight_to_346 : BoundOn (fun _ ↦ True) (1 / 5) 8 (173 / 5) := by
  exact
    BoundOn.all_types
      ((semi_bound_eight_to_346.weaken (by norm_num only)).restrict le_rfl (by norm_num only))
      square_bound_eight_to_346 half_log_prefix_346.1 half_log_prefix_346.2
      uniform_bound_eight_to_346

/-- On [8, 34.6] under GRH, the least rejecting prime for any odd
composite is bounded by coefficient 0.20 times the squared logarithm. -/
public theorem least_rejecting_prime_le_346 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ (173 / 5 : ℝ)) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (1 / 5 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_346 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
