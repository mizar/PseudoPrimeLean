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
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTRh245
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSquarePrefix423
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalytic4234
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix423

/-! # Coefficient 0.245 for all five factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Keep the five factor-class certificates through this cutoff for
interval composition at this coefficient. -/
private theorem factor_bounds_to_423 : FactorBounds (49 / 200) 8 423 := by
  exact
    FactorBounds.mk semi_bound_eight_to_423 square_bound_eight_to_423 half_log_prefix_423.1
      half_log_prefix_423.2 uniform_bound_eight_to_423

/-- Under GRH, odd composites with log in [8, 423.4] have a prime
Miller–Rabin rejection at coefficient `49 / 200`. -/
public theorem bound_eight_to_4234 : BoundOn (fun _ ↦ True) (49 / 200) 8 (2117 / 5) := by
  have h :=
    nonukt_rh245.restrict (by norm_num only : (342 : ℚ) ≤ 423)
      (by norm_num only : (2117 / 5) ≤ (663 : ℚ))
  have hh :=
    half_log_shift16 (c := 49 / 200) (u := 423) (v := (2117 / 5))
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    FactorBounds.all_types <|
      factor_bounds_to_423.join
        (FactorBounds.mk (h.on_subclass fun _ ↦ SemiFactors.not_uniform)
          (h.on_subclass fun _ ↦ SquareFactor.not_uniform) hh.1 hh.2 (uniform_bound_423_to_4234))
        le_rfl

/-- Under GRH, the least prime rejecting an odd composite with log in
`[8, 423.4]` is at most `(49/200) * (log n)^2`. -/
public theorem least_rejecting_prime_le_4234 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ (2117 / 5)) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (49 / 200 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_4234 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
