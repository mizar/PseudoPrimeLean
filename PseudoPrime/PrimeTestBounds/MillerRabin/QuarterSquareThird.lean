/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime

import PseudoPrime.Analysis.LogTaylorBounds

public import PseudoPrime.PrimeTest.MillerRabin.Decomposition
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSquareSecond
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNineCount90

/-! # Extended square-factor certificate -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

set_option maxHeartbeats 800000 in
-- The weighted nine-prime family exceeds the default heartbeat limit.
/-- A prime-square divisor with base at most 2292 gives a prime rejecting
witness through 23. -/
theorem square_witness_23_le2292 {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) (hp2292 : p ≤ 2292) : HasRejectingPrime n 23 := by
  by_cases hp390 : p ≤ 390
  · exact square_witness_23_le390 hn ho hp hdiv hp390
  · have hp391 : 391 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_not_ge hp390)
    have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
    have hp2 : p ≠ 2 := ho.ne_two_of_dvd_nat hpn
    let S := target028NinePrimes.toFinset
    let w := target028NineWeight
    let F := weightedPrimeFamily S w 90
    have hprime : ∀ r ∈ S, r.Prime := fun r hr ↦
      (target028Nine_supply r (List.mem_toFinset.mp hr)).1
    have hbound : ∀ r ∈ S, r ≤ 23 := fun r hr ↦
      (target028Nine_supply r (List.mem_toFinset.mp hr)).2.1
    have hw : ∀ r ∈ S, Real.log r ≤ (w r : ℝ) / 10 := fun r hr ↦
      (target028Nine_supply r (List.mem_toFinset.mp hr)).2.2
    have hwpos : ∀ r ∈ S, 1 ≤ w r := fun r hr ↦ target028Nine_labels.2.2 r (List.mem_toFinset.mp hr)
    have hsub : ∀ T ∈ F, ∀ r ∈ T, r ∈ S := fun T hT ↦
      ((mem_weightedPrimeFamily S w 90 hwpos T).mp hT).1
    have hcost : ∀ T ∈ F, (T.map w).sum ≤ 90 := fun T hT ↦
      ((mem_weightedPrimeFamily S w 90 hwpos T).mp hT).2
    have hc : F.card = 1146 := by
      have h := quarter_nine90_family_card 90 (by decide)
      change F.card = 1146 at h
      exact h
    have hcount : p - 1 < 2 * F.card := by
      rw [hc]
      exact (Nat.sub_lt hp.pos (by decide : 0 < 1)).trans_le hp2292
    have h391 :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck 391 9 32 (59 / 10) 6 = true from by
            decide +kernel)).1
    norm_num only [Rat.cast_ofNat, Rat.cast_div] at h391
    have hlogp := Real.log_le_log (by norm_num only : (0 : ℝ) < 391) (Nat.cast_le.mpr hp391)
    have hbudget : Real.log 2 + (90 : ℝ) / 10 < Real.log ((p ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [Real.log_two_lt_d9, h391, hlogp]
    obtain ⟨r, hr, hb, hf⟩ :=
      exists_prime_reject_prime_pow_signed hn ho hp hp2 (by decide : 0 < 2) hdiv S F 23 90 w 10
        (by norm_num only) hsub hprime hbound hw hcost hbudget hcount
    exact ⟨r, hr, Nat.cast_le.mpr hb, hf⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
