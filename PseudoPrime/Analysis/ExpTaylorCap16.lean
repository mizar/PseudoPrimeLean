/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LogTaylorBounds

/-! Exact denominator clearing for the 16-term positive Taylor cap. -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Compute the integer numerator of the 16-term Taylor cap at the scaled argument
\`A / G\`, with denominator \`16! * G^16\`. The last term accounts for the tail. -/
def expTaylorNumerator (G A : ℕ) : ℕ :=
  (∑ i ∈ Finset.range 16, ((16 : ℕ).factorial / i.factorial) * A ^ i * G ^ (16 - i)) + 2 * A ^ 16

/-- Clear the common denominator on one Taylor monomial using factorial divisibility. -/
private theorem expTaylorTerm_cast {G : ℕ} (hG : 0 < G) (A i : ℕ) (hi : i ≤ 16) :
    (↑(((16 : ℕ).factorial / i.factorial) * A ^ i * G ^ (16 - i)) : ℚ) =
      ((A : ℚ) / G) ^ i / (i.factorial : ℚ) * ((16 : ℕ).factorial * (G : ℚ) ^ 16) := by
  have hd : i.factorial ∣ (16 : ℕ).factorial := Nat.factorial_dvd_factorial hi
  have hfac :
    (↑((16 : ℕ).factorial / i.factorial) : ℚ) * (i.factorial : ℚ) = (16 : ℕ).factorial := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hpow : (G : ℚ) ^ i * (G : ℚ) ^ (16 - i) = (G : ℚ) ^ 16 := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  have hg : (0 : ℚ) < G := Nat.cast_pos.mpr hG
  have hf : (0 : ℚ) < i.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  simp only [Nat.cast_mul, Nat.cast_pow, div_pow, div_div]
  rw [← hpow, ← hfac]
  symm
  calc
    ((A : ℚ) ^ i / ((G : ℚ) ^ i * (i.factorial : ℚ))) *
          ((↑((16 : ℕ).factorial / i.factorial) : ℚ) * (i.factorial : ℚ) *
            ((G : ℚ) ^ i * (G : ℚ) ^ (16 - i))) =
        ((A : ℚ) ^ i / ((G : ℚ) ^ i * (i.factorial : ℚ)) * ((G : ℚ) ^ i * (i.factorial : ℚ))) *
          ((↑((16 : ℕ).factorial / i.factorial) : ℚ) * (G : ℚ) ^ (16 - i)) :=
      by ring
    _ = _ := by
      rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hg.ne') hf.ne')]
      ring

/-- Clear the same denominator on the doubled term of degree 16. -/
private theorem expTaylorTail_cast {G : ℕ} (hG : 0 < G) (A : ℕ) :
    (↑(2 * A ^ 16 : ℕ) : ℚ) =
      ((A : ℚ) / G) ^ 16 / ((16 : ℕ).factorial : ℚ) * 2 * ((16 : ℕ).factorial * (G : ℚ) ^ 16) := by
  have hg : (0 : ℚ) < G := Nat.cast_pos.mpr hG
  have hf : (0 : ℚ) < (16 : ℕ).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, div_pow, div_div]
  symm
  calc
    _ =
        ((A : ℚ) ^ 16 / ((G : ℚ) ^ 16 * ((16 : ℕ).factorial : ℚ)) *
            ((G : ℚ) ^ 16 * ((16 : ℕ).factorial : ℚ))) *
          2 :=
      by ring
    _ = _ := by
      rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hg.ne') hf.ne')]
      ring

/-- The integer numerator equals the rational Taylor cap multiplied by its positive
common denominator when the grid is positive. Expand the sum termwise. -/
theorem expTaylorNumerator_cast {G : ℕ} (hG : 0 < G) (A : ℕ) :
    (expTaylorNumerator G A : ℚ) =
      ((∑ i ∈ Finset.range 16, ((A : ℚ) / G) ^ i / (i.factorial : ℚ)) +
          ((A : ℚ) / G) ^ 16 / ((16 : ℕ).factorial : ℚ) * 2) *
        ((16 : ℕ).factorial * (G : ℚ) ^ 16) := by
  rw [expTaylorNumerator, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul,
    expTaylorTail_cast hG]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ expTaylorTerm_cast hG A i (Finset.mem_range.mp hi).le

/-- For a positive grid, the integer test on the scaled exponential bound \`E\`
is equivalent to the rational Taylor comparison. Clear both positive denominators. -/
theorem expTaylor_check_iff {G : ℕ} (hG : 0 < G) (A E : ℕ) :
    E * expTaylorNumerator G A ≤ (16 : ℕ).factorial * G ^ 17 ↔
      (E / (G : ℚ)) *
          ((∑ i ∈ Finset.range 16, ((A : ℚ) / G) ^ i / (i.factorial : ℚ)) +
            ((A : ℚ) / G) ^ 16 / ((16 : ℕ).factorial : ℚ) * 2) ≤
        1 := by
  have hg : (0 : ℚ) < G := Nat.cast_pos.mpr hG
  have hf : (0 : ℚ) < (16 : ℕ).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd : 0 < ((16 : ℕ).factorial : ℚ) * (G : ℚ) ^ 16 := mul_pos hf (pow_pos hg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ hg, one_mul, ← mul_le_mul_iff_of_pos_right hd, mul_assoc, ←
    expTaylorNumerator_cast hG]
  have hGden :
    (G : ℚ) * (((16 : ℕ).factorial : ℚ) * (G : ℚ) ^ 16) =
      ((16 : ℕ).factorial : ℚ) * (G : ℚ) ^ 17 := by
    rw [show (G : ℚ) ^ 17 = (G : ℚ) ^ 16 * G from pow_succ _ _]
    ring
  rw [hGden]
  exact_mod_cast Iff.rfl

/-- For a positive grid, comparing a natural number with a squared rational
endpoint equals the cross-multiplied natural-number comparison. -/
theorem scaledRoot_check_iff {G : ℕ} (hG : 0 < G) (v s : ℕ) :
    v * G ^ 2 ≤ s ^ 2 ↔ (v : ℚ) ≤ (s / (G : ℚ)) ^ 2 := by
  rw [div_pow, le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hG : (0 : ℚ) < G) _)]
  exact_mod_cast Iff.rfl

end PseudoPrime.Analysis
