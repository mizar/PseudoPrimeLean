/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix513
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShift16
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTIndexBand
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTRh245
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformSquare5433
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformSquare55611

/-! # Coefficient 0.2499 for all five factor classes through log 556.11 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, an odd composite with log in [8, 556.11] has a prime rejecting
base at most 0.2499 times its squared log. Extend the earlier prefix with the
RH, half-log, and finite Chebyshev bounds on the five classes. -/
public theorem bound_eight_to_55611 : BoundOn (fun _ ↦ True) (2499 / 10000) 8 (55611 / 100) := by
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
    (bound_eight_to_513.weaken (by norm_num only : (249 / 1000 : ℚ) ≤ 2499 / 10000)).join
      (BoundOn.all_types (h.on_subclass fun _ ↦ SemiFactors.not_uniform)
        (h.on_subclass fun _ ↦ SquareFactor.not_uniform) hh.1 hh.2 hu)
      le_rfl

/-- Under GRH the least prime rejecting base for an odd composite with
logarithm in [8, 556.11] satisfies the coefficient 0.2499 bound. -/
public theorem least_rejecting_prime_le_55611 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ 55611 / 100) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (2499 / 10000 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_55611 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
