/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogPrefix245
public import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix274
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix274
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix274

/-! # Coefficient 0.17 for all factor classes through logarithm 27.4 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, every odd composite with logarithm in [8, 27.4] has a
prime rejecting base at most 0.17 times its squared logarithm.
The five factor-class bounds give the same coefficient and interval. -/
public theorem bound_eight_to_274 : BoundOn (fun _ ↦ True) (17 / 100) 8 (137 / 5) := by
  exact
    BoundOn.all_types semi_bound_eight_to_274 square_bound_eight_to_274
      ((four_bound_eight_to_32.weaken (by norm_num only)).restrict le_rfl (by norm_num only))
      ((three_bound_eight_to_32.weaken (by norm_num only)).restrict le_rfl (by norm_num only))
      uniform_bound_eight_to_274

/-- Under GRH, the least prime rejecting an odd composite at logarithmic scale
in [8, 27.4] is at most seventeen hundredths times the squared logarithm. -/
public theorem least_rejecting_prime_le_274 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ (137 / 5 : ℝ)) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (17 / 100 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_274 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
