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
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformSquare55611

/-! # Shared coefficient base through log 556.11 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Keep the five factor-class certificates through this cutoff for
interval composition at this coefficient. -/
public theorem factor_bounds_to_55611 : FactorBounds (2499 / 10000) 8 (55611 / 100) := by
  have h :=
    (nonukt_rh245.weaken (by norm_num only : (49 / 200 : ℚ) ≤ 2499 / 10000)).restrict
      (by norm_num only : (342 : ℚ) ≤ 513) (by norm_num only : (55611 / 100 : ℚ) ≤ 663)
  have hh :=
    half_log_shift16 (c := 2499 / 10000) (u := 513) (v := 55611 / 100)
      (by norm_num only [Rat.cast_ofNat]) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_ofNat]) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  have hcoef : (2495 / 10000 : ℚ) ≤ 2499 / 10000 := by norm_num only
  have hu := (uniform_square_5433.weaken hcoef).join uniform_square_55611 (by norm_num only)
  exact
    (factor_bounds_to_513.weaken (by norm_num only : (249 / 1000 : ℚ) ≤ 2499 / 10000)).join
      (FactorBounds.mk (h.on_subclass fun _ ↦ SemiFactors.not_uniform)
        (h.on_subclass fun _ ↦ SquareFactor.not_uniform) hh.1 hh.2 hu)
      le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
