/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogPrefixes
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShift16
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorB225
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorB225Anchors
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN225
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN225Anchors
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN225E
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN225EAnchors
public import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTIndexBand
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix466
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix466
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalytic140
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix130

/-! # Coefficient 0.225 for all five factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Join the checked small and large Fermat-index cases in this band. -/
private theorem band_b225 : BoundOn (fun n ↦ ¬UniformKorseltTriple n) (9 / 40) (233 / 5) 90 := by
  apply
    BoundOn.nonukt_of_index (s := 23717 / 50000) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using interior_b225_anchors
  · simpa only [HasRejectingPrime, Rat.cast_div, Rat.cast_ofNat] using @exists_reject_b225_large

/-- Join the checked small and large Fermat-index cases in this band. -/
private theorem band_n225 : BoundOn (fun n ↦ ¬UniformKorseltTriple n) (9 / 40) (90) 130 := by
  apply
    BoundOn.nonukt_of_index (s := 23717 / 50000) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using interior_n225_anchors
  · simpa only [HasRejectingPrime, Rat.cast_div, Rat.cast_ofNat] using @exists_reject_n225_large

/-- Under GRH, certify each factor class on `[8, 130]` at coefficient `9 / 40`
for composition with the subsequent interval. -/
private theorem factor_bounds_to_130 : FactorBounds (9 / 40) 8 130 := by
  have hcoef : (21 / 100 : ℚ) ≤ 9 / 40 := by norm_num only
  have h := band_b225.join band_n225 le_rfl
  have hh :=
    half_log_shift16 (c := 9 / 40) (u := 233 / 5) (v := 130)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    FactorBounds.mk
      ((semi_bound_eight_to_466.weaken hcoef).join (h.on_subclass fun _ ↦ SemiFactors.not_uniform)
        (by norm_num only))
      ((square_bound_eight_to_466.weaken hcoef).join
        (h.on_subclass fun _ ↦ SquareFactor.not_uniform) le_rfl)
      ((half_log_prefix_466.1.weaken hcoef).join hh.1 le_rfl)
      ((half_log_prefix_466.2.weaken hcoef).join hh.2 le_rfl) uniform_prefix_225

/-- On [130, 138], join the small-index anchors and the large-index Abel estimate. -/
private theorem band_n225e : BoundOn (fun n ↦ ¬UniformKorseltTriple n) (9 / 40) 130 138 := by
  apply
    BoundOn.nonukt_of_index (s := 23717 / 50000) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using interior_n225e_anchors
  · simpa only [HasRejectingPrime, Rat.cast_div, Rat.cast_ofNat] using @exists_reject_n225e_large

/-- Under GRH, odd composites with log in [8, 138] have a prime
Miller–Rabin rejection at coefficient `9 / 40`. -/
public theorem bound_eight_to_138 : BoundOn (fun _ ↦ True) (9 / 40) 8 138 := by
  have hh :=
    half_log_shift16 (c := 9 / 40) (u := 130) (v := 138)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    FactorBounds.all_types <|
      factor_bounds_to_130.join
        (FactorBounds.mk (band_n225e.on_subclass fun _ ↦ SemiFactors.not_uniform)
          (band_n225e.on_subclass fun _ ↦ SquareFactor.not_uniform) hh.1 hh.2
          (uniform_bound_130_to_140.restrict le_rfl (by norm_num only)))
        le_rfl

/-- Under GRH, the least prime rejecting an odd composite with log in
`[8, 138]` is at most `(9/40) * (log n)^2`. -/
public theorem least_rejecting_prime_le_138 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ 138) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (9 / 40 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_138 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
