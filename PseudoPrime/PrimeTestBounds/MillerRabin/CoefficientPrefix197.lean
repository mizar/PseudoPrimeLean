/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogPrefixes
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShift16
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN23E
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN23EAnchors
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN23P
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN23PAnchors
public import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTIndexBand
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSquarePrefix120
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix238

/-! # Coefficient 0.230 for all five factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Join the checked small and large Fermat-index cases in this band. -/
private theorem band_n23p : BoundOn (fun n ↦ ¬UniformKorseltTriple n) (23 / 100) (120) 190 := by
  apply
    BoundOn.nonukt_of_index (s := 23979 / 50000) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using interior_n23p_anchors
  · simpa only [HasRejectingPrime, Rat.cast_div, Rat.cast_ofNat] using @exists_reject_n23p_large

/-- Under GRH, certify each factor class on `[8, 190]` at coefficient `23 / 100`
for composition with the subsequent interval. -/
private theorem factor_bounds_to_190 : FactorBounds (23 / 100) 8 190 := by
  have h := band_n23p
  have hh :=
    half_log_shift16 (c := 23 / 100) (u := 120) (v := 190)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    FactorBounds.mk
      ((semi_bound_eight_to_120).join (h.on_subclass fun _ ↦ SemiFactors.not_uniform) le_rfl)
      ((square_bound_eight_to_120).join (h.on_subclass fun _ ↦ SquareFactor.not_uniform) le_rfl)
      ((half_log_prefix_120.1).join hh.1 le_rfl) ((half_log_prefix_120.2).join hh.2 le_rfl)
      (uniform_bound_eight_to_238.restrict le_rfl (by norm_num only))

/-- On [190, 197], join the small-index anchors and the large-index Abel estimate. -/
private theorem band_n23e : BoundOn (fun n ↦ ¬UniformKorseltTriple n) (23 / 100) 190 197 := by
  apply
    BoundOn.nonukt_of_index (s := 23979 / 50000) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using interior_n23e_anchors
  · simpa only [HasRejectingPrime, Rat.cast_div, Rat.cast_ofNat] using @exists_reject_n23e_large

/-- Under GRH, odd composites with log in [8, 197] have a prime
Miller–Rabin rejection at coefficient `23 / 100`. -/
public theorem bound_eight_to_197 : BoundOn (fun _ ↦ True) (23 / 100) 8 197 := by
  have hh :=
    half_log_shift16 (c := 23 / 100) (u := 190) (v := 197)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact
    FactorBounds.all_types <|
      factor_bounds_to_190.join
        (FactorBounds.mk (band_n23e.on_subclass fun _ ↦ SemiFactors.not_uniform)
          (band_n23e.on_subclass fun _ ↦ SquareFactor.not_uniform) hh.1 hh.2
          (uniform_bound_eight_to_238.restrict (by norm_num only) (by norm_num only)))
        le_rfl

/-- Under GRH, the least prime rejecting an odd composite with log in
`[8, 197]` is at most `(23/100) * (log n)^2`. -/
public theorem least_rejecting_prime_le_197 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ 197) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (23 / 100 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_197 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
