/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientBase55611
public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShift16
public import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTIndexBand
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTRh245
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformSquare560

/-! # Coefficient 0.24995 for all five factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, odd composites with log in [8, 560] have a prime
Miller–Rabin rejection at coefficient `4999 / 20000`. -/
public theorem bound_eight_to_560 : BoundOn (fun _ ↦ True) (4999 / 20000) 8 560 := by
  have hw := nonukt_rh245.weaken (by norm_num only : (49 / 200 : ℚ) ≤ 4999 / 20000)
  have h :=
    hw.restrict (by norm_num only : (342 : ℚ) ≤ (5561 / 10)) (by norm_num only : 560 ≤ (663 : ℚ))
  have hh :=
    half_log_shift16 (c := 4999 / 20000) (u := (5561 / 10)) (v := 560)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    FactorBounds.all_types <|
      (factor_bounds_to_55611.weaken (by norm_num only : (2499 / 10000 : ℚ) ≤ 4999 / 20000)).join
        (FactorBounds.mk (h.on_subclass fun _ ↦ SemiFactors.not_uniform)
          (h.on_subclass fun _ ↦ SquareFactor.not_uniform) hh.1 hh.2 (uniform_square_560))
        (by norm_num only)

/-- Under GRH, the least prime rejecting an odd composite with log in
`[8, 560]` is at most `(4999/20000) * (log n)^2`. -/
public theorem least_rejecting_prime_le_560 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ 560) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (4999 / 20000 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_560 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
