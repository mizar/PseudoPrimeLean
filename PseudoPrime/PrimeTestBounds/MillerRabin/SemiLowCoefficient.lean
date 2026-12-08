/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.FourPrimeSupply
import PseudoPrime.PrimeTestBounds.MillerRabin.PairSmallWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.SignedWeightedCell
import PseudoPrime.Analysis.LogTaylorBounds

/-! # The first semiprime coefficient cell -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified family has 27 elements at budget 13, so its doubled count
has logarithm at least 3.9889. -/
private theorem four_prime_log_count_thirteen :
    (39889 / 10000 : ℝ) ≤
      Real.log
        ((2 * (weightedPrimeFamily fourPrimeLabels.toFinset fourPrimeWeight 13).card : ℕ) : ℝ) := by
  rw [four_prime_family_count, four_prime_count_13]
  have hc : Analysis.rationalLogIntervalCheck 54 6 16 (39889 / 10000) 4 = true := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.reduceMul, Nat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound hc).1

/-- For an odd ordered semiprime up to logarithm 9.02, GRH gives a rejecting
prime through seven. The signed four-prime count leaves only the small
larger-factor case, which is covered by the radius-3.3165 pointwise anchor. -/
theorem exists_prime_reject_semi_seven {n p q : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hq : q.Prime) (horder : p < q) (hprod : n = p * q)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hL : Real.log n ≤ 451 / 50) :
    HasRejectingPrime n 7 := by
  have ha : Real.log 2 + (13 : ℝ) / 3 ≤ 2533 / 500 := by linarith only [Real.log_two_lt_d9]
  have hl : max (2533 / 500 : ℝ) (Real.log n - 39889 / 10000) ≤ 2533 / 500 :=
    max_le le_rfl (by linarith only [hL])
  have hlabels := fun r hr ↦ four_prime_labels r (List.mem_toFinset.mp hr)
  exact
    exists_prime_reject_weighted_cell hn ho hp hq hprod fourPrimeLabels.toFinset fourPrimeWeight 13
      7 3 (by norm_num only) (fun r hr ↦ (hlabels r hr).2.2) (fun r hr ↦ (hlabels r hr).1)
      (fun r hr ↦ (hlabels r hr).2.1) (fun _ hr ↦ four_prime_weight_log (List.mem_toFinset.mp hr))
      ha four_prime_log_count_thirteen le_rfl
      (fun hqsmall ↦ semiprime_pointwise_7 hn ho hp hq horder hprod hg (hqsmall.trans hl))

/-- On the closed logarithmic interval from eight to 9.02, odd semiprimes
satisfy the coefficient four twenty-fifths under GRH. -/
theorem semi_bound_eight_to_902 : BoundOn SemiFactors (4 / 25) 8 (451 / 50) := by
  apply
    BoundOn.of_fixed (B := 7) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  intro n hn ho _ hsemi hg hL
  obtain ⟨p, q, hp, hq, horder, hprod⟩ := hsemi
  exact
    exists_prime_reject_semi_seven hn ho hp hq horder hprod hg
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hL)

end PseudoPrime.PrimeTestBounds.MillerRabin
