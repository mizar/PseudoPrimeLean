/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
public import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime

import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShiftIntervals
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix245
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix245
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix245

/-! # The first adopted coefficient through logarithm 24.5 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Join the initial four-factor cells with the certified shifts through 44. -/
public theorem four_bound_eight_to_44 : BoundOn FourFactors (4 / 25) 8 44 :=
  four_bound_eight_to_twenty.join
    (fun n hn ho hc ht hg ha hb ↦ half_log_shift_to_44 n hn ho hc (Or.inl ht) hg ha hb) le_rfl

/-- Join the initial nonuniform squarefree triple cells with the certified shifts through 44. -/
public theorem three_bound_eight_to_44 : BoundOn ThreeNonUKT (4 / 25) 8 44 :=
  three_nonuniform_8_to20.join
    (fun n hn ho hc ht hg ha hb ↦ half_log_shift_to_44 n hn ho hc (Or.inr ht) hg ha hb) le_rfl

/-- Under GRH, odd composites with logarithm in [8, 24.5] admit a prime
Miller–Rabin rejecting witness at most 0.16 times the squared logarithm.
The uniform triple prefix and the four other factor bounds cover all inputs. -/
public theorem bound_eight_to_245 : BoundOn (fun _ ↦ True) (4 / 25) 8 (49 / 2) := by
  exact
    BoundOn.all_types semi_bound_eight_to_245 square_bound_eight_to_245
      (four_bound_eight_to_44.restrict le_rfl (by norm_num only))
      (three_bound_eight_to_44.restrict le_rfl (by norm_num only)) uniform_bound_eight_to_245

/-- Under GRH, the least prime rejecting an odd composite at logarithmic scale
in [8, 24.5] is at most four twenty-fifths times the squared logarithm. -/
public theorem least_rejecting_prime_le_245 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : (8 : ℝ) ≤ Real.log n)
    (hb : Real.log n ≤ (49 / 2 : ℝ)) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (4 / 25 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have hw :=
    bound_eight_to_245 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using ha)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hb)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw.exists_least

/-- For the four-factor and nonuniform squarefree triple classes, the least
rejecting prime under GRH
is at most four twenty-fifths times the squared logarithm on `[8, 44]`. -/
public theorem least_rejecting_prime_le_44 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (ht : FourFactors n ∨ ThreeNonUKT n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (ha : 8 ≤ Real.log n)
    (hb : Real.log n ≤ 44) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ (4 / 25 : ℝ) * Real.log n ^ 2 ∧
        ∀ r : ℕ, r.Prime → ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) → p ≤ r := by
  have ha' : ((8 : ℚ) : ℝ) ≤ Real.log n := by simpa only [Rat.cast_ofNat] using ha
  have hb' : Real.log n ≤ ((44 : ℚ) : ℝ) := by simpa only [Rat.cast_ofNat] using hb
  have h :=
    ht.elim (fun h ↦ four_bound_eight_to_44 n hn ho hc h hg ha' hb')
      (fun h ↦ three_bound_eight_to_44 n hn ho hc h hg ha' hb')
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h.exists_least

end PseudoPrime.PrimeTestBounds.MillerRabin
