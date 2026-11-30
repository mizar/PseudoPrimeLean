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
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformSquare5433
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformSquare5465

/-! # Coefficient 0.2495 for all five factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Keep the five factor-class certificates through this cutoff for
interval composition at this coefficient. -/
private theorem factor_bounds_to_5433 : FactorBounds (2495 / 10000) 8 (5433 / 10) := by
  have h :=
    (nonukt_rh245.weaken (by norm_num only : (49 / 200 : ℚ) ≤ 2495 / 10000)).restrict
      (by norm_num only : (342 : ℚ) ≤ 513) (by norm_num only : (5433 / 10 : ℚ) ≤ 663)
  have hh :=
    half_log_shift16 (c := 2495 / 10000) (u := 513) (v := 5433 / 10)
      (by norm_num only [Rat.cast_ofNat]) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_ofNat]) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    (factor_bounds_to_513.weaken (by norm_num only : (249 / 1000 : ℚ) ≤ 2495 / 10000)).join
      (FactorBounds.mk (h.on_subclass fun _ ↦ SemiFactors.not_uniform)
        (h.on_subclass fun _ ↦ SquareFactor.not_uniform) hh.1 hh.2 uniform_square_5433)
      le_rfl

/-- Under GRH, odd composites with log in [8, 546.5] have a prime
Miller–Rabin rejection at coefficient `2495 / 10000`. -/
public theorem bound_eight_to_5465 : BoundOn (fun _ ↦ True) (2495 / 10000) 8 (1093 / 2) := by
  have hw := nonukt_rh245.weaken (by norm_num only : (49 / 200 : ℚ) ≤ 2495 / 10000)
  have h :=
    hw.restrict (by norm_num only : (342 : ℚ) ≤ (5433 / 10))
      (by norm_num only : (1093 / 2) ≤ (663 : ℚ))
  have hh :=
    half_log_shift16 (c := 2495 / 10000) (u := (5433 / 10)) (v := (1093 / 2))
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    FactorBounds.all_types <|
      factor_bounds_to_5433.join
        (FactorBounds.mk (h.on_subclass fun _ ↦ SemiFactors.not_uniform)
          (h.on_subclass fun _ ↦ SquareFactor.not_uniform) hh.1 hh.2 (uniform_square_5465))
        le_rfl

/-- Under GRH, the least prime rejecting an odd composite with log in
`[8, 546.5]` is at most `(2495/10000) * (log n)^2`. -/
public theorem least_rejecting_prime_le_5465 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ (1093 / 2)) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (2495 / 10000 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_5465 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
