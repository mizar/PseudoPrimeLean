/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientBase513
public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShift16
public import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTIndexBand
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTRh245
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalytic5161
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformSquare522

/-! # Coefficient 0.249 for all five factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Keep the five factor-class certificates through this cutoff for
interval composition at this coefficient. -/
private theorem factor_bounds_to_5161 : FactorBounds (249 / 1000) 8 (5161 / 10) := by
  have h :=
    (nonukt_rh245.weaken (by norm_num only : (49 / 200 : ℚ) ≤ 249 / 1000)).restrict
      (by norm_num only : (342 : ℚ) ≤ 513) (by norm_num only : (5161 / 10 : ℚ) ≤ 663)
  have hh :=
    half_log_shift16 (c := 249 / 1000) (u := 513) (v := 5161 / 10)
      (by norm_num only [Rat.cast_ofNat]) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_ofNat]) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    factor_bounds_to_513.join
      (FactorBounds.mk (h.on_subclass fun _ ↦ SemiFactors.not_uniform)
        (h.on_subclass fun _ ↦ SquareFactor.not_uniform) hh.1 hh.2 uniform_bound_513_to_5161)
      le_rfl

/-- Under GRH, odd composites with log in [8, 522] have a prime
Miller–Rabin rejection at coefficient `249 / 1000`. -/
public theorem bound_eight_to_522 : BoundOn (fun _ ↦ True) (249 / 1000) 8 522 := by
  have hw := nonukt_rh245.weaken (by norm_num only : (49 / 200 : ℚ) ≤ 249 / 1000)
  have h :=
    hw.restrict (by norm_num only : (342 : ℚ) ≤ (5161 / 10)) (by norm_num only : 522 ≤ (663 : ℚ))
  have hh :=
    half_log_shift16 (c := 249 / 1000) (u := (5161 / 10)) (v := 522)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    FactorBounds.all_types <|
      factor_bounds_to_5161.join
        (FactorBounds.mk (h.on_subclass fun _ ↦ SemiFactors.not_uniform)
          (h.on_subclass fun _ ↦ SquareFactor.not_uniform) hh.1 hh.2 (uniform_square_522))
        le_rfl

/-- Under GRH, the least prime rejecting an odd composite with log in
`[8, 522]` is at most `(249/1000) * (log n)^2`. -/
public theorem least_rejecting_prime_le_522 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ 522) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (249 / 1000 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_522 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
