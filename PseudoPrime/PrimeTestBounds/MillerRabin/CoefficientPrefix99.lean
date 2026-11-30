/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogPrefixes
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShift16
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN22E
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN22EAnchors
public import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTIndexBand
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTPrefix90
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix466
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix466
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalytic100
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix90

/-! # Coefficient 0.22 for all five factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A class excluding uniform triples inherits the checked non-UKT band. -/
private theorem nonukt_band {T : ℕ → Prop} (hT : ∀ n, T n → ¬UniformKorseltTriple n) :
    BoundOn T (11 / 50) (233 / 5) 90 := fun n hn ho hc ht hg hl hu ↦
  bound_nonukt_466_to90 n hn ho hc (hT n ht) hg hl hu

/-- Under GRH, certify each factor class on `[8, 90]` at coefficient `11/50`
for composition with the subsequent interval. -/
private theorem factor_bounds_to_90 : FactorBounds (11 / 50) 8 90 := by
  have hcoef : (21 / 100 : ℚ) ≤ 11 / 50 := by norm_num only
  have hh :=
    half_log_shift16 (c := 11 / 50) (u := 233 / 5) (v := 90)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    FactorBounds.mk
      ((semi_bound_eight_to_466.weaken hcoef).join (nonukt_band fun _ ↦ SemiFactors.not_uniform)
        (by norm_num only))
      ((square_bound_eight_to_466.weaken hcoef).join (nonukt_band fun _ ↦ SquareFactor.not_uniform)
        le_rfl)
      ((half_log_prefix_466.1.weaken hcoef).join hh.1 le_rfl)
      ((half_log_prefix_466.2.weaken hcoef).join hh.2 le_rfl) uniform_prefix_220

/-- On [90, 99], join the small-index anchors and the large-index Abel estimate. -/
private theorem band_n22e : BoundOn (fun n ↦ ¬UniformKorseltTriple n) (11 / 50) 90 99 := by
  apply
    BoundOn.nonukt_of_index (s := 5863 / 12500) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using interior_n22e_anchors
  · simpa only [HasRejectingPrime, Rat.cast_div, Rat.cast_ofNat] using @exists_reject_n22e_large

/-- Under GRH, odd composites with log in [8, 99] have a prime
Miller–Rabin rejection at coefficient `11 / 50`. -/
public theorem bound_eight_to_99 : BoundOn (fun _ ↦ True) (11 / 50) 8 99 := by
  have hh :=
    half_log_shift16 (c := 11 / 50) (u := 90) (v := 99)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    FactorBounds.all_types <|
      factor_bounds_to_90.join
        (FactorBounds.mk (band_n22e.on_subclass fun _ ↦ SemiFactors.not_uniform)
          (band_n22e.on_subclass fun _ ↦ SquareFactor.not_uniform) hh.1 hh.2
          (uniform_bound_90_to_100.restrict le_rfl (by norm_num only)))
        le_rfl

/-- Under GRH, the least prime rejecting an odd composite with log in
`[8, 99]` is at most `(11/50) * (log n)^2`. -/
public theorem least_rejecting_prime_le_99 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ 99) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (11 / 50 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_99 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
