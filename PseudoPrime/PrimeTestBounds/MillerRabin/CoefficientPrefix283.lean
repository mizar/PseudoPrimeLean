/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix280
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShift17
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN235E
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN235EAnchors
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTIndexBand
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalytic283

/-! # Coefficient 0.235 for all five factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- On [280, 283], join the small-index anchors and the large-index comparison. -/
private theorem band_n235e : BoundOn (fun n ↦ ¬UniformKorseltTriple n) (47 / 200) 280 283 := by
  apply
    BoundOn.nonukt_of_index (s := 12119 / 25000) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using interior_n235e_anchors
  · simpa only [HasRejectingPrime, Rat.cast_div, Rat.cast_ofNat] using @exists_reject_n235e_large

/-- Under GRH, odd composites with log in [8, 283] have a prime
Miller–Rabin rejection at coefficient `47 / 200`. -/
public theorem bound_eight_to_283 : BoundOn (fun _ ↦ True) (47 / 200) 8 283 := by
  have hh :=
    half_log_shift17 (c := 47 / 200) (u := 280) (v := 283)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    bound_eight_to_280.join
      (BoundOn.all_types (band_n235e.on_subclass fun _ ↦ SemiFactors.not_uniform)
        (band_n235e.on_subclass fun _ ↦ SquareFactor.not_uniform) hh.1 hh.2
        (uniform_bound_280_to_283))
      le_rfl

/-- Under GRH, the least prime rejecting an odd composite with log in
`[8, 283]` is at most `(47/200) * (log n)^2`. -/
public theorem least_rejecting_prime_le_283 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ 283) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (47 / 200 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_283 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
