/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LowerOddLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Angle indices from integer logarithms for short zero boxes -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The 28-term lower tick for the logarithm of a ratio between 1 and 2.
The scale is 10^24. The rounded power recurrence uses the exact rational
square of the reduced argument. -/
@[expose]
def shortMantissa (n d : ℕ) : ℕ :=
  (Analysis.lowerOddSteps (10 ^ 24) (n - d) (n + d) 28).2

/-- After 28 odd powers, the log series tail at one third is below one tick. -/
private theorem short_log_tail {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1 / 3) :
    let t := (10 : ℝ) ^ 24 * 2 * ∑ i ∈ Finset.range 28, z ^ (2 * i + 1) / (2 * i + 1)
    t ≤ 10 ^ 24 * Real.log ((1 + z) / (1 - z)) ∧
      10 ^ 24 * Real.log ((1 + z) / (1 - z)) ≤ t + 1 := by
  intro t
  let S : ℝ := ∑ i ∈ Finset.range 28, z ^ (2 * i + 1) / (2 * i + 1)
  have hl := Real.sum_range_le_log_div hz₀ (hz₁.trans_lt (by norm_num only)) 28
  have hu := Real.log_div_le_sum_range_add hz₀ (hz₁.trans_lt (by norm_num only)) 28
  change S ≤ 1 / 2 * Real.log ((1 + z) / (1 - z)) at hl
  change 1 / 2 * Real.log ((1 + z) / (1 - z)) ≤ S + z ^ 57 / (1 - z ^ 2) at hu
  have hsq := pow_le_pow_left₀ hz₀ hz₁ 2
  have hd : 0 < 1 - z ^ 2 := by linarith only [hsq]
  have hpow := pow_le_pow_left₀ hz₀ hz₁ 57
  have htail : 10 ^ 24 * 2 * z ^ 57 / (1 - z ^ 2) ≤ 1 :=
    (div_le_iff₀ hd).mpr (by linarith only [hsq, hpow])
  rw [mul_div_assoc] at htail
  change (10 : ℝ) ^ 24 * 2 * S ≤ _ ∧ _ ≤ 10 ^ 24 * 2 * S + 1
  constructor <;> linarith only [hl, hu, htail]

/-- For d ≤ n ≤ 2d and d positive, rounding the odd powers and truncating
the series loses fewer than 120 ticks. The argument is at most one third. -/
theorem short_mantissa_bounds {n d : ℕ} (hd : 0 < d) (hl : d ≤ n) (hu : n ≤ 2 * d) :
    (shortMantissa n d : ℝ) ≤ 10 ^ 24 * Real.log ((n : ℝ) / d) ∧
      10 ^ 24 * Real.log ((n : ℝ) / d) ≤ (shortMantissa n d : ℝ) + 120 := by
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
  have ht := short_log_tail hz₀ hz₁
  rw [he] at ht
  have hb :=
    Analysis.lower_odd_error (hd.trans_le (Nat.le_add_left d n))
      (show z = (↑(n - d) : ℝ) / ↑(n + d) by rw [Nat.cast_sub hl, Nat.cast_add]) hz₁ (10 ^ 24) 28
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hb
  unfold shortMantissa
  exact ⟨hb.1.trans ht.1, ht.2.trans (by linarith only [hb.2])⟩

/-- Reduce p by its greatest dyadic lower bound and sum lower ticks for
the mantissa and k copies of log 2. The upper allowance is 120(k+1). -/
@[expose]
def shortLog (p : ℕ) : ℕ × ℕ :=
  let k := p.log2
  let l := k * shortMantissa 2 1 + shortMantissa p (2 ^ k)
  (l, l + 120 * (k + 1))

/-- Every positive integer p admits this outward 24-decimal enclosure.
Binary scaling keeps the recurrence uniform over all prime bases. -/
theorem short_log_bounds {p : ℕ} (hp : 0 < p) :
    (10 : ℝ) ^ 24 * Real.log p ∈ Set.Icc ((shortLog p).1 : ℝ) ((shortLog p).2 : ℝ) := by
  let k := p.log2
  have hu : p ≤ 2 * 2 ^ k := (Nat.lt_log2_self (n := p)).le.trans_eq (pow_succ' 2 k)
  have h := short_mantissa_bounds (Nat.two_pow_pos k) (Nat.log2_self_le hp.ne') hu
  have h₂ := short_mantissa_bounds (n := 2) (d := 1) (by decide) (by decide) (by decide)
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one] at h₂
  rw [Nat.cast_pow, Nat.cast_ofNat,
    Real.log_div (Nat.cast_ne_zero.mpr hp.ne') (pow_ne_zero _ (by norm_num only : (2 : ℝ) ≠ 0)),
    Real.log_pow] at h
  have hl := mul_le_mul_of_nonneg_left h₂.1 (Nat.cast_nonneg k)
  have hh := mul_le_mul_of_nonneg_left h₂.2 (Nat.cast_nonneg k)
  simp only [shortLog, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Set.mem_Icc]
  dsimp only [k] at h hl hh
  constructor <;> linarith only [h.1, h.2, hl, hh]

/-- With p at most 1600, the log scale needs at most eleven blocks
of 120 ticks. The last bound ensures the angle stays in range. -/
theorem short_log_ticks {p : ℕ} (hp : 0 < p) (hu : p ≤ 1600) :
    ((shortLog p).1 : ℝ) ≤ 10 ^ 24 * Real.log p ∧
      10 ^ 24 * Real.log p ≤ ((shortLog p).1 : ℝ) + 1320 ∧ Real.log p ≤ 10 := by
  have h : p < 2 ^ 11 := lt_of_le_of_lt hu (by decide)
  have hk : p.log2 + 1 ≤ 11 := (Nat.log2_lt hp.ne').mpr h
  obtain ⟨hl, hh⟩ := short_log_bounds hp
  refine ⟨hl, hh.trans ?_, ?_⟩
  · have hw : (shortLog p).2 = (shortLog p).1 + 120 * (p.log2 + 1) := rfl
    rw [hw, Nat.cast_add]
    exact add_le_add le_rfl (by exact_mod_cast Nat.mul_le_mul_left 120 hk)
  · have hlog :=
      Real.log_le_log (Nat.cast_pos.mpr hp : (0 : ℝ) < p)
        (show (p : ℝ) ≤ 2 ^ 11 by exact_mod_cast h.le)
    rw [Real.log_pow] at hlog
    norm_num only at hlog
    linarith only [hlog, Real.log_two_lt_d9]

/-- A center in billionths and a lower log in units of 10^(-24) yield
the downward rounded phase index in the same log units. -/
@[expose]
def shortIndex (m l : ℕ) : ℕ :=
  m * l / 10 ^ 9

/-- The floor operation loses less than one tick of the angle grid. -/
private theorem short_index_bounds (m l : ℕ) :
    (shortIndex m l : ℝ) * 10 ^ 9 ≤ (m : ℝ) * l ∧
      (m : ℝ) * l ≤ (shortIndex m l : ℝ) * 10 ^ 9 + 10 ^ 9 := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.div_add_mod (m * l) (10 ^ 9))
  have hr : (((m * l) % 10 ^ 9 : ℕ) : ℝ) < 10 ^ 9 := by
    exact_mod_cast Nat.mod_lt (m * l) (by decide : 0 < 10 ^ 9)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [mul_comm ((10 : ℝ) ^ 9)] at h
  unfold shortIndex
  exact
    ⟨(le_add_of_nonneg_right (Nat.cast_nonneg _)).trans_eq h,
      h.symm.le.trans (add_le_add le_rfl hr.le)⟩

/-- At height at most 6000 the complete angle error, including the
integer division and logarithm, is at most one 48-bit unit. -/
theorem short_index_error {p m : ℕ} (hp : 0 < p) (hu : p ≤ 1600) (hm : (m : ℝ) / 10 ^ 9 ≤ 6000) :
    let x := shortIndex m (shortLog p).1
    (x : ℝ) / 10 ^ 24 ≤ 60000 ∧
      |(m : ℝ) / 10 ^ 9 * Real.log p - (x : ℝ) / 10 ^ 24| ≤ 1 / 2 ^ 48 := by
  obtain ⟨hl, hh, he⟩ := short_log_ticks hp hu
  obtain ⟨ha, hb⟩ := short_index_bounds m (shortLog p).1
  have h₁ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m)
  have h₂ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m)
  have h₃ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m)
  dsimp only
  rw [abs_le]
  exact
    ⟨by linarith only [ha, h₁, h₃, hm], by linarith only [ha, h₁], by linarith only [hb, h₂, hm]⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
