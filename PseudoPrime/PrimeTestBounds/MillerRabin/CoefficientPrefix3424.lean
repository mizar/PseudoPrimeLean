/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogPrefixes
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShift16
public import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTIndexBand
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTRh24
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSquarePrefix342
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalytic3424
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix342

/-! # Coefficient 0.24 for all five factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Keep the five factor-class certificates through this cutoff for
interval composition at this coefficient. -/
private theorem factor_bounds_to_342 : FactorBounds (6 / 25) 8 342 := by
  exact
    FactorBounds.mk semi_bound_eight_to_342 square_bound_eight_to_342 half_log_prefix_342.1
      half_log_prefix_342.2 uniform_bound_eight_to_342

/-- Under GRH, odd composites with log in [8, 342.4] have a prime
Miller–Rabin rejection at coefficient `6 / 25`. -/
public theorem bound_eight_to_3424 : BoundOn (fun _ ↦ True) (6 / 25) 8 (1712 / 5) := by
  have h :=
    nonukt_rh24_ext.restrict (by norm_num only : (280 : ℚ) ≤ 342)
      (le_rfl : (1712 / 5 : ℚ) ≤ 1712 / 5)
  have hh :=
    half_log_shift16 (c := 6 / 25) (u := 342) (v := (1712 / 5))
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    FactorBounds.all_types <|
      factor_bounds_to_342.join
        (FactorBounds.mk (h.on_subclass fun _ ↦ SemiFactors.not_uniform)
          (h.on_subclass fun _ ↦ SquareFactor.not_uniform) hh.1 hh.2 (uniform_bound_342_to_3424))
        le_rfl

/-- Under GRH, the least prime rejecting an odd composite with log in
`[8, 342.4]` is at most `(6/25) * (log n)^2`. -/
public theorem least_rejecting_prime_le_3424 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ (1712 / 5)) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (6 / 25 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_3424 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
