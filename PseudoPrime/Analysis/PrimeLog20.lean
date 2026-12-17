/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LowerOddLog

/-! # Twenty-decimal integer logarithms for prime-power weights -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The 24-term lower tick for the logarithm of a ratio between 1 and 2.
The scale is 10^20. The rounded power recurrence uses the exact rational
square of the reduced argument. -/
def logMantissa20 (n d : ℕ) : ℕ :=
  (lowerOddSteps (10 ^ 20) (n - d) (n + d) 24).2

private theorem log_tail20 {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1 / 3) :
    let t := (10 : ℝ) ^ 20 * 2 *
      ∑ i ∈ Finset.range 24, z ^ (2 * i + 1) / (2 * i + 1)
    t ≤ 10 ^ 20 * Real.log ((1 + z) / (1 - z)) ∧
      10 ^ 20 * Real.log ((1 + z) / (1 - z)) ≤ t + 1 := by
  intro t
  let S : ℝ := ∑ i ∈ Finset.range 24, z ^ (2 * i + 1) / (2 * i + 1)
  have hl := Real.sum_range_le_log_div hz₀ (hz₁.trans_lt (by norm_num only)) 24
  have hu := Real.log_div_le_sum_range_add hz₀ (hz₁.trans_lt (by norm_num only)) 24
  change S ≤ 1 / 2 * Real.log ((1 + z) / (1 - z)) at hl
  change 1 / 2 * Real.log ((1 + z) / (1 - z)) ≤ S + z ^ 49 / (1 - z ^ 2) at hu
  have hsq := pow_le_pow_left₀ hz₀ hz₁ 2
  have hd : 0 < 1 - z ^ 2 := by linarith only [hsq]
  have hpow := pow_le_pow_left₀ hz₀ hz₁ 49
  have htail : 10 ^ 20 * 2 * z ^ 49 / (1 - z ^ 2) ≤ 1 :=
    (div_le_iff₀ hd).mpr (by linarith only [hsq, hpow])
  rw [mul_div_assoc] at htail
  change (10 : ℝ) ^ 20 * 2 * S ≤ _ ∧ _ ≤ 10 ^ 20 * 2 * S + 1
  constructor <;> linarith only [hl, hu, htail]

/-- For d ≤ n ≤ 2d and d positive, rounding the odd powers and truncating
the series loses fewer than 100 ticks. The argument is at most one third. -/
theorem log_mantissa20_bounds {n d : ℕ} (hd : 0 < d) (hl : d ≤ n) (hu : n ≤ 2 * d) :
    (logMantissa20 n d : ℝ) ≤ 10 ^ 20 * Real.log ((n : ℝ) / d) ∧
      10 ^ 20 * Real.log ((n : ℝ) / d) ≤ (logMantissa20 n d : ℝ) + 100 := by
  let z := ((n : ℝ) - d) / (n + d)
  have hd' : 0 < (n : ℝ) + d := by exact_mod_cast hd.trans_le (Nat.le_add_left d n)
  have hl' : (d : ℝ) ≤ n := by exact_mod_cast hl
  have hu' : (n : ℝ) ≤ 2 * d := by exact_mod_cast hu
  have hz₀ : 0 ≤ z := div_nonneg (sub_nonneg.mpr hl') hd'.le
  have hz₁ : z ≤ 1 / 3 := (div_le_iff₀ hd').mpr (by linarith only [hu'])
  have he : (1 + z) / (1 - z) = (n : ℝ) / d := by
    apply (div_eq_div_iff (by linarith only [hz₁]) (Nat.cast_ne_zero.mpr hd.ne')).mpr
    have h := div_mul_cancel₀ ((n : ℝ) - d) hd'.ne'
    change z * ((n : ℝ) + d) = (n : ℝ) - d at h
    linear_combination h
  have ht := log_tail20 hz₀ hz₁
  rw [he] at ht
  have hb := lower_odd_error (hd.trans_le (Nat.le_add_left d n))
    (show z = (↑(n - d) : ℝ) / ↑(n + d) by rw [Nat.cast_sub hl, Nat.cast_add]) hz₁
    (10 ^ 20) 24
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hb
  unfold logMantissa20
  exact ⟨hb.1.trans ht.1, ht.2.trans (by linarith only [hb.2])⟩

/-- Reduce p by its greatest dyadic lower bound and sum lower ticks for
the mantissa and k copies of log 2. The upper allowance is 100(k+1). -/
def primeLog20 (p : ℕ) : ℕ × ℕ :=
  let k := p.log2
  let l := k * logMantissa20 2 1 + logMantissa20 p (2 ^ k)
  (l, l + 100 * (k + 1))

/-- Every positive integer p admits this outward 20-decimal enclosure.
Binary scaling keeps the recurrence uniform over all prime bases. -/
theorem prime_log20_bounds {p : ℕ} (hp : 0 < p) :
    (10 : ℝ) ^ 20 * Real.log p ∈
      Set.Icc ((primeLog20 p).1 : ℝ) ((primeLog20 p).2 : ℝ) := by
  let k := p.log2
  have hu : p ≤ 2 * 2 ^ k := (Nat.lt_log2_self (n := p)).le.trans_eq (pow_succ' 2 k)
  have h := log_mantissa20_bounds (Nat.two_pow_pos k) (Nat.log2_self_le hp.ne') hu
  have h₂ := log_mantissa20_bounds (n := 2) (d := 1) (by decide) (by decide) (by decide)
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one] at h₂
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_div (Nat.cast_ne_zero.mpr hp.ne')
    (pow_ne_zero _ (by norm_num only : (2 : ℝ) ≠ 0)), Real.log_pow] at h
  have hl := mul_le_mul_of_nonneg_left h₂.1 (Nat.cast_nonneg k)
  have hh := mul_le_mul_of_nonneg_left h₂.2 (Nat.cast_nonneg k)
  simp only [primeLog20, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Set.mem_Icc]
  dsimp only [k] at h hl hh
  constructor <;> linarith only [h.1, h.2, hl, hh]

end PseudoPrime.Analysis
