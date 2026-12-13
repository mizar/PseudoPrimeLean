/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogPrefixes
public import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShiftIntervals
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix346
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix346
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix346

/-! # Coefficients 0.18 and 0.20 for all five factor classes -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, the five factor classes give a rejecting prime bounded by
coefficient 0.18 times the squared logarithm throughout [8, 30.6]. -/
public theorem bound_eight_to_306 : BoundOn (fun _ ↦ True) (9 / 50) 8 (153 / 5) := by
  exact
    BoundOn.all_types
      ((semi_bound_eight_to_306.weaken (by norm_num only)).restrict le_rfl (by norm_num only))
      (square_bound_eight_to_35.restrict le_rfl (by norm_num only)) half_log_prefix_306.1
      half_log_prefix_306.2 uniform_bound_eight_to_306

/-- On [8, 30.6] under GRH, the least rejecting prime for any odd
composite is bounded by coefficient 0.18 times the squared logarithm. -/
public theorem least_rejecting_prime_le_306 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ (153 / 5 : ℝ)) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (9 / 50 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_306 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

/-- Join the coefficient 0.18 four-factor prefix with the certified shifts through 99. -/
public theorem four_bound_eight_to_99 : BoundOn FourFactors ((559 / 1250 : ℚ) ^ 2) 8 99 :=
  (half_log_prefix_306.1.weaken (by norm_num only)).join
    (fun n hn ho hc ht hg ha hb ↦ half_log_shift_to_99 n hn ho hc (Or.inl ht) hg ha hb) le_rfl

/-- Join the coefficient 0.18 nonuniform triple prefix with the certified shifts through 99. -/
public theorem three_bound_eight_to_99 : BoundOn ThreeNonUKT ((559 / 1250 : ℚ) ^ 2) 8 99 :=
  (half_log_prefix_306.2.weaken (by norm_num only)).join
    (fun n hn ho hc ht hg ha hb ↦ half_log_shift_to_99 n hn ho hc (Or.inr ht) hg ha hb) le_rfl

/-- Under GRH, the five factor classes give a rejecting prime bounded by
coefficient 0.20 times the squared logarithm throughout [8, 34.6]. -/
public theorem bound_eight_to_346 : BoundOn (fun _ ↦ True) (1 / 5) 8 (173 / 5) := by
  exact
    BoundOn.all_types
      ((semi_bound_eight_to_346.weaken (by norm_num only)).restrict le_rfl (by norm_num only))
      square_bound_eight_to_346
      ((four_bound_eight_to_99.weaken (by norm_num only)).restrict le_rfl (by norm_num only))
      ((three_bound_eight_to_99.weaken (by norm_num only)).restrict le_rfl (by norm_num only))
      uniform_bound_eight_to_346

/-- On [8, 34.6] under GRH, the least rejecting prime for any odd
composite is bounded by coefficient 0.20 times the squared logarithm. -/
public theorem least_rejecting_prime_le_346 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ (173 / 5 : ℝ)) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (1 / 5 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_346 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hw.exists_least

/-- For the four-factor and nonuniform squarefree triple classes, the least
rejecting prime under GRH
is strictly below one fifth times the squared logarithm on `[8, 99]`. -/
public theorem least_rejecting_prime_lt_99 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (ht : FourFactors n ∨ ThreeNonUKT n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : 8 ≤ Real.log n)
    (hb : Real.log n ≤ 99) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) < (1 / 5 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have ha' : ((8 : ℚ) : ℝ) ≤ Real.log n := by simpa only [Rat.cast_ofNat] using ha
  have hb' : Real.log n ≤ ((99 : ℚ) : ℝ) := by simpa only [Rat.cast_ofNat] using hb
  have h :=
    ht.elim (fun h ↦ four_bound_eight_to_99 n hn ho hc h hg ha' hb')
      (fun h ↦ three_bound_eight_to_99 n hn ho hc h hg ha' hb')
  obtain ⟨p, hp, hf, hle, hm⟩ := h.exists_least
  have hL : 0 < Real.log n := (by norm_num only : (0 : ℝ) < 8).trans_le ha
  have hcoeff : ((((559 / 1250 : ℚ) ^ 2 : ℚ) : ℝ)) < 1 / 5 := by
    norm_num only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat]
  exact ⟨p, hp, hf, hle.trans_lt (mul_lt_mul_of_pos_right hcoeff (pow_pos hL 2)), hm⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
