/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogPrefixes
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShift16
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorB215
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorB215Anchors
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN215
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN215Anchors
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN215E
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN215EAnchors
public import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTIndexBand
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix466
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix466
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix70

/-! # Coefficient 0.215 for all five factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Join the checked small and large Fermat-index cases in this band. -/
private theorem band_b215 : BoundOn (fun n ↦ ¬UniformKorseltTriple n) (43 / 200) (233 / 5) 55 := by
  apply BoundOn.nonukt_of_index (s := 1449 / 3125) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using interior_b215_anchors
  · simpa only [HasRejectingPrime, Rat.cast_div, Rat.cast_ofNat] using @exists_reject_b215_large

/-- Join the checked small and large Fermat-index cases in this band. -/
private theorem band_n215 : BoundOn (fun n ↦ ¬UniformKorseltTriple n) (43 / 200) 55 65 := by
  apply BoundOn.nonukt_of_index (s := 1449 / 3125) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using interior_n215_anchors
  · simpa only [HasRejectingPrime, Rat.cast_div, Rat.cast_ofNat] using @exists_reject_n215_large

/-- Under GRH, certify each factor class on `[8, 65]` at coefficient `43 / 200`
for composition with the subsequent interval. -/
private theorem factor_bounds_to_65 : FactorBounds (43 / 200) 8 65 := by
  have hcoef : (21 / 100 : ℚ) ≤ 43 / 200 := by norm_num only
  have h := band_b215.join band_n215 le_rfl
  have hh :=
    half_log_shift16 (c := 43 / 200) (u := 233 / 5) (v := 65)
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
      ((half_log_prefix_466.2.weaken hcoef).join hh.2 le_rfl)
      (uniform_prefix_215.restrict le_rfl (by norm_num only))

/-- On [65, 70], join the small-index anchors and the large-index Abel estimate. -/
private theorem band_n215e : BoundOn (fun n ↦ ¬UniformKorseltTriple n) (43 / 200) 65 70 := by
  apply BoundOn.nonukt_of_index (s := 1449 / 3125) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using interior_n215e_anchors
  · simpa only [HasRejectingPrime, Rat.cast_div, Rat.cast_ofNat] using @exists_reject_n215e_large

/-- Under GRH, odd composites with log in [8, 70] have a prime
Miller–Rabin rejection at coefficient `43 / 200`. -/
public theorem bound_eight_to_70 : BoundOn (fun _ ↦ True) (43 / 200) 8 70 := by
  have hh :=
    half_log_shift16 (c := 43 / 200) (u := 65) (v := 70)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    FactorBounds.all_types <|
      factor_bounds_to_65.join
        (FactorBounds.mk (band_n215e.on_subclass fun _ ↦ SemiFactors.not_uniform)
          (band_n215e.on_subclass fun _ ↦ SquareFactor.not_uniform) hh.1 hh.2
          (uniform_prefix_215.restrict (by norm_num only) le_rfl))
        le_rfl

/-- Under GRH, the least prime rejecting an odd composite with log in
`[8, 70]` is at most `(43/200) * (log n)^2`. -/
public theorem least_rejecting_prime_le_70 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ 70) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (43 / 200 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_70 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
