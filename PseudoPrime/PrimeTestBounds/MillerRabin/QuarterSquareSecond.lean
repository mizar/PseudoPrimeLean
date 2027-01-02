/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime

import PseudoPrime.Analysis.LogTaylorBounds

public import PseudoPrime.PrimeTestBounds.MillerRabin.SignedPrimeProductTransfer
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNineCount

/-! # Signed-product square-factor cell -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Let `p²` divide an odd `n > 1`. Take primes through 23 with positive weights
bounding ten times each logarithm. If the family at budget `H` has `count`
members, `p ≤ 2 * count` and `log 2 + H / 10 < log (p²)`, a prime through 23
rejects `n`. Apply the signed-product bound with arbitrary labels and weights.
The three square-factor cells can then supply their checked counts directly. -/
theorem square_witness_of_family {n p H count : ℕ} {primes : List ℕ} {w : ℕ → ℕ} (hn : 1 < n)
    (ho : Odd n) (hp : p.Prime) (hdiv : p ^ 2 ∣ n)
    (hs : ∀ r ∈ primes, r.Prime ∧ r ≤ 23 ∧ Real.log r ≤ (w r : ℝ) / 10)
    (hwpos : ∀ r ∈ primes, 0 < w r)
    (hbudget : Real.log 2 + (H : ℝ) / 10 < Real.log ((p ^ 2 : ℕ) : ℝ))
    (hc : (weightedPrimeFamily primes.toFinset w H).card = count) (hle : p ≤ 2 * count) :
    HasRejectingPrime n 23 := by
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
  have hp2 : p ≠ 2 := ho.ne_two_of_dvd_nat hpn
  let S := primes.toFinset
  let F := weightedPrimeFamily S w H
  have hprime : ∀ r ∈ S, r.Prime := fun r hr ↦ (hs r (List.mem_toFinset.mp hr)).1
  have hbound : ∀ r ∈ S, r ≤ 23 := fun r hr ↦ (hs r (List.mem_toFinset.mp hr)).2.1
  have hw : ∀ r ∈ S, Real.log r ≤ (w r : ℝ) / 10 := fun r hr ↦ (hs r (List.mem_toFinset.mp hr)).2.2
  have hpos : ∀ r ∈ S, 1 ≤ w r := fun r hr ↦ hwpos r (List.mem_toFinset.mp hr)
  have hsub : ∀ T ∈ F, ∀ r ∈ T, r ∈ S := fun T hT ↦ ((mem_weightedPrimeFamily S w H hpos T).mp hT).1
  have hcost : ∀ T ∈ F, (T.map w).sum ≤ H := fun T hT ↦
    ((mem_weightedPrimeFamily S w H hpos T).mp hT).2
  have hcount : p - 1 < 2 * F.card :=
    (Nat.sub_lt hp.pos (by decide : 0 < 1)).trans_le (hle.trans_eq (congrArg (2 * ·) hc.symm))
  obtain ⟨r, hr, hb, hf⟩ :=
    exists_prime_reject_prime_pow_signed hn ho hp hp2 (by decide : 0 < 2) hdiv S F 23 H w 10
      (by norm_num only) hsub hprime hbound hw hcost hbudget hcount
  exact ⟨r, hr, Nat.cast_le.mpr hb, hf⟩

/-- A prime-square divisor with base at most 390 gives a prime rejecting
witness through 23. -/
theorem square_witness_23_le390 {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) (hp390 : p ≤ 390) : HasRejectingPrime n 23 := by
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
  by_cases hpSmall : p ≤ 23
  · exact
      ⟨p, hp, Nat.cast_le.mpr hpSmall,
        PrimeTest.strongMillerRabinPass_not_of_prime_dvd hn ho hp hpn⟩
  · have hp29 : 29 ≤ p := by
      by_contra h
      have hnp : ∀ k ∈ Finset.Icc 24 28, ¬Nat.Prime k := by decide +kernel
      exact
        hnp p
          (Finset.mem_Icc.mpr
            ⟨Nat.succ_le_of_lt (Nat.lt_of_not_ge hpSmall), Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h)⟩)
          hp
    have h29 :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck 29 5 32 (336 / 100) 4 = true from by
            decide +kernel)).1
    norm_num only [Rat.cast_ofNat, Rat.cast_div] at h29
    have hlogp := Real.log_le_log (by norm_num only : (0 : ℝ) < 29) (Nat.cast_le.mpr hp29)
    have hbudget : Real.log 2 + ((60 : ℕ) : ℝ) / 10 < Real.log ((p ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [Real.log_two_lt_d9, h29, hlogp]
    exact
      square_witness_of_family (H := 60) (count := 195) hn ho hp hdiv target028Nine_supply
        target028Nine_labels.2.2 hbudget (quarter_nine_family_card 60 (by decide)) hp390

end PseudoPrime.PrimeTestBounds.MillerRabin
