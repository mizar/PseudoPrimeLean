/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.FourPrimeSupply
import PseudoPrime.PrimeTestBounds.MillerRabin.SignedWeightedCell
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Prime witnesses through seven for low square-divisor inputs -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem log_11_lower : (239 / 100 : ℝ) ≤ Real.log 11 := by
  have hc : Analysis.rationalLogIntervalCheck 11 4 16 (239 / 100) (241 / 100) = true := by
    decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (Analysis.rationalLogIntervalCheck_sound hc).1

private theorem log_47_lower : (385 / 100 : ℝ) ≤ Real.log 47 := by
  have hc : Analysis.rationalLogIntervalCheck 47 6 16 (385 / 100) (386 / 100) = true := by
    decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (Analysis.rationalLogIntervalCheck_sound hc).1

private theorem log_193_lower : (526 / 100 : ℝ) ≤ Real.log 193 := by
  have hc : Analysis.rationalLogIntervalCheck 193 8 16 (526 / 100) (528 / 100) = true := by
    decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (Analysis.rationalLogIntervalCheck_sound hc).1

private theorem log_492_lower : (619 / 100 : ℝ) ≤ Real.log 492 := by
  have hc : Analysis.rationalLogIntervalCheck 492 9 16 (619 / 100) (621 / 100) = true := by
    decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (Analysis.rationalLogIntervalCheck_sound hc).1

/-- Apply the signed four-prime family at any certified budget and factor range. -/
private theorem square_four_prime_cell {n p H C : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) (hpC : p ≤ 2 * C) (hC : weightedPrimeCount id [3, 4, 5, 6] H = C)
    (hbudget : Real.log 2 + (H : ℝ) / 3 < Real.log ((p ^ 2 : ℕ) : ℝ)) : HasRejectingPrime n 7 := by
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
  have hlabels := fun r hr ↦ four_prime_labels r (List.mem_toFinset.mp hr)
  have hcount :
    p - 1 < 2 * (weightedPrimeFamily fourPrimeLabels.toFinset fourPrimeWeight H).card := by
    rw [four_prime_family_count, hC]
    exact (Nat.sub_lt hp.pos (by decide : 0 < 1)).trans_le hpC
  obtain ⟨r, hr, hb, hf⟩ :=
    exists_prime_reject_pow_weighted hn ho hp (ho.ne_two_of_dvd_nat hpn) (by decide : 0 < 2) hdiv
      fourPrimeLabels.toFinset fourPrimeWeight H 7 3 (by norm_num only)
      (fun r hr ↦ (hlabels r hr).2.2) (fun r hr ↦ (hlabels r hr).1) (fun r hr ↦ (hlabels r hr).2.1)
      (fun _ hr ↦ four_prime_weight_log (List.mem_toFinset.mp hr)) hbudget hcount
  exact ⟨r, hr, Nat.cast_le.mpr hb, hf⟩

/-- Transfer a rationally certified lower logarithm at a factor endpoint to
the signed budget at any larger factor. -/
private theorem square_signed_budget {a p H : ℕ} {l : ℝ} (ha : 0 < a) (hap : a ≤ p)
    (hl : l ≤ Real.log a) (hnum : (694 / 1000 : ℝ) + (H : ℝ) / 3 < 2 * l) :
    Real.log 2 + (H : ℝ) / 3 < Real.log ((p ^ 2 : ℕ) : ℝ) := by
  have hp := hl.trans (Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hap))
  rw [Nat.cast_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hp, hnum, Real.log_two_lt_d9]

/-- A square divisor in an odd input of logarithm at most twelve yields a prime
rejecting witness through seven. There are three signed budget ranges after
the direct prime-divisor case. -/
theorem exists_prime_reject_square_seven {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) (hL : Real.log n ≤ 12) : HasRejectingPrime n 7 := by
  by_cases hp7 : p ≤ 7
  · have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
    exact
      ⟨p, hp, Nat.cast_le.mpr hp7, PrimeTest.strongMillerRabinPass_not_of_prime_dvd hn ho hp hpn⟩
  by_cases hp46 : p ≤ 46
  · have h11 : 11 ≤ p := by
      by_contra h
      exact
        (show ∀ k ∈ Finset.Icc 8 10, ¬Nat.Prime k by decide +kernel) p
          (Finset.mem_Icc.mpr
            ⟨Nat.succ_le_of_lt (lt_of_not_ge hp7), Nat.le_pred_of_lt (lt_of_not_ge h)⟩)
          hp
    exact
      square_four_prime_cell hn ho hp hdiv hp46 four_prime_count_12
        (square_signed_budget (by decide) h11 log_11_lower (by norm_num only))
  by_cases hp192 : p ≤ 192
  · exact
      square_four_prime_cell hn ho hp hdiv hp192 four_prime_count_21
        (square_signed_budget (by decide) (Nat.succ_le_of_lt (lt_of_not_ge hp46)) log_47_lower
          (by norm_num only))
  have hp492 : p ≤ 492 := by
    by_contra h
    have hlog :=
      log_492_lower.trans
        (Real.log_le_log (by norm_num only : (0 : ℝ) < 492)
          (Nat.cast_le.mpr (Nat.le_of_lt (lt_of_not_ge h))))
    have hs :=
      Real.log_le_log (Nat.cast_pos.mpr (pow_pos hp.pos 2))
        (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.zero_lt_of_lt hn) hdiv))
    rw [Nat.cast_pow, Real.log_pow] at hs
    norm_num only [Nat.cast_ofNat] at hs
    linarith only [hL, hlog, hs]
  exact
    square_four_prime_cell hn ho hp hdiv hp492 four_prime_count_29
      (square_signed_budget (by decide) (Nat.succ_le_of_lt (lt_of_not_ge hp192)) log_193_lower
        (by norm_num only))

/-- The square-divisor class satisfies the coefficient four twenty-fifths on
the closed logarithmic interval from eight to twelve. -/
theorem square_bound_eight_to_twelve : BoundOn SquareFactor (4 / 25) 8 12 := by
  apply
    BoundOn.of_fixed (B := 7) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  intro n hn ho _ hsq _ hL
  obtain ⟨p, hp, hdiv⟩ := hsq
  exact
    exists_prime_reject_square_seven hn ho hp hdiv (hL.trans_eq (by norm_num only [Rat.cast_ofNat]))

end PseudoPrime.PrimeTestBounds.MillerRabin
