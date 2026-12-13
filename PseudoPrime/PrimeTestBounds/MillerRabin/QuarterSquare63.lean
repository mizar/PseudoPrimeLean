/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed373
public import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed373Data
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimePowerCount

import PseudoPrime.Analysis.LogTaylorBounds

public import PseudoPrime.PrimeTest.MillerRabin.Decomposition
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSquareCommon
import PseudoPrime.PrimeTestBounds.MillerRabin.SquareSeed89Stage414
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed373Bounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeCountExtend

/-! # Square-factor witnesses on logarithmic scales 42.5 to 63 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A square divisor of an input of logarithmic scale at most 63 has base at most
60000000000000. A rational logarithm certificate bounds its square. -/
private theorem bound63 {n p : ℕ} (hn : 1 < n) (hdiv : p ^ 2 ∣ n) (hU : Real.log n ≤ (63 : ℝ)) :
    p ≤ 60000000000000 := by
  have hcert :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 3600000000000000000000000000 92 32 63 65 = true by
          decide +kernel)).1
  norm_num only [Rat.cast_ofNat] at hcert
  have hnle : n ≤ 3600000000000000000000000000 := by
    have hlog : Real.log (n : ℝ) ≤ Real.log (3600000000000000000000000000 : ℝ) := hU.trans hcert
    exact_mod_cast
      (Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn))
            (by norm_num only : (0 : ℝ) < 3600000000000000000000000000)).mp
        hlog
  have hpsq : p ^ 2 ≤ 3600000000000000000000000000 :=
    (Nat.le_of_dvd (Nat.zero_lt_of_lt hn) hdiv).trans hnle
  nlinarith only [hpsq]

/-- A base at least 1000000000001 has square logarithm above budget 552/10.
A rational logarithm certificate supplies the strict margin. -/
theorem square_factor_budget_552 {p : ℕ} (hbig : 1000000000001 ≤ p) :
    (552 : ℝ) / 10 < Real.log ((p ^ 2 : ℕ) : ℝ) := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 1000000000001 40 32 (2761 / 100) 29 = true by
          decide +kernel)).1
  norm_num only [Rat.cast_ofNat, Rat.cast_div] at h
  have hl := Real.log_le_log (by norm_num only : (0 : ℝ) < 1000000000001) (Nat.cast_le.mpr hbig)
  rw [Nat.cast_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h, hl]

-- The weighted count reduces the entire prime seed through 373.
set_option maxRecDepth 32768 in
/-- The checked count through 373 yields an original-input rejecting prime
when its budget is below the prime-square logarithm and its count covers the
prime divisor. -/
theorem exists_prime_reject_square_seed373 {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) (A C : ℕ) (hC : C ≤ weightedPrimeCount id primeSeed373Weights A)
    (hpC : p ≤ C) (hbudget : (A : ℝ) / 10 < Real.log ((p ^ 2 : ℕ) : ℝ)) :
    ∃ r : ℕ, r.Prime ∧ r ≤ 373 ∧ ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) := by
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
  have hp2 : p ≠ 2 := ho.ne_two_of_dvd_nat hpn
  have hc : p - 1 < C := (Nat.sub_lt hp.pos (by decide : 0 < 1)).trans_le hpC
  exact
    exists_prime_reject_prime_pow_count hn ho hp hp2 (by decide : 0 < 2) hdiv primeSeed373Primes
      primeSeed373Weights 373 A (C) primeSeed373Weight 10 (by norm_num only) primeSeed373_labels.1
      (fun r hr ↦ (primeSeed373_prime_supply r hr).1)
      (fun r hr ↦ (primeSeed373_prime_supply r hr).2) primeSeed373_labels.2.2
      primeSeed373_weight_bounds primeSeed373_labels.2.1 hbudget hc hC

/-- The count at budget 414 gives a rejecting prime at most 373 for a prime-square
divisor with base at most a trillion. Use the earlier bound 89 below the budget. -/
private theorem square_trillion {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) (hb : p ≤ 1000000000000) : HasRejectingPrime n 373 := by
  by_cases h : p ≤ 1054033525
  · obtain ⟨r, hr, hrB, hf⟩ := square_reject_le1054 hn ho hp hdiv h
    exact ⟨r, hr, (Nat.cast_le.mpr hrB).trans (by norm_num only : (89 : ℝ) ≤ 373), hf⟩
  obtain ⟨r, hr, hrB, hf⟩ :=
    exists_prime_reject_square_seed373 hn ho hp hdiv 414 1488482619460 primeSeed373_count_414
      (hb.trans (by decide)) (square_factor_budget_414 (Nat.succ_le_of_lt (Nat.lt_of_not_ge h)))
  exact ⟨r, hr, Nat.cast_le.mpr hrB, hf⟩

/-- For an odd input with a prime-square divisor of base at most 68854718408873,
the weighted counts at budgets 414 and 500 give a rejecting prime at most 373.
Above one trillion the strict budget 552 also suffices for 500. -/
theorem square_witness_373_of_le {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) (hb : p ≤ 68854718408873) : HasRejectingPrime n 373 := by
  by_cases h : p ≤ 1000000000000
  · exact square_trillion hn ho hp hdiv h
  have hx := square_factor_budget_552 (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
  obtain ⟨r, hr, hrB, hf⟩ :=
    exists_prime_reject_square_seed373 hn ho hp hdiv 500 68854718408873 primeSeed373_count_500 hb
      (by
        norm_num only [Nat.cast_ofNat]; linarith only [hx])
  exact ⟨r, hr, Nat.cast_le.mpr hrB, hf⟩

/-- For logarithms at most 63, the prime-square divisor has base at most
60000000000000, so the fixed cutoff 373 applies to the original input. -/
theorem square_witness_373_to_63 {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) (hU : Real.log n ≤ 63) : HasRejectingPrime n 373 := by
  exact square_witness_373_of_le hn ho hp hdiv ((bound63 hn hdiv hU).trans (by decide))

/-- On the closed logarithmic interval [42.5, 63], the fixed cutoff 373 is
at most one quarter of the squared logarithm for odd inputs with a square divisor. -/
theorem quarter_square_425_63 {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime) (hdiv : p ^ 2 ∣ n)
    (hL : (85 / 2 : ℝ) ≤ Real.log n) (hU : Real.log n ≤ 63) :
    HasRejectingPrime n ((1 / 4 : ℝ) * Real.log n ^ 2) := by
  exact (square_witness_373_to_63 hn ho hp hdiv hU).mono (by nlinarith only [hL])

end PseudoPrime.PrimeTestBounds.MillerRabin
