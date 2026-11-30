/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix65
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShift16
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN215E
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN215EAnchors
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTIndexBand
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix70

/-! # Coefficient 0.215 for all five factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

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
    bound_eight_to_65.join
      (BoundOn.all_types (band_n215e.on_subclass fun _ ↦ SemiFactors.not_uniform)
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
