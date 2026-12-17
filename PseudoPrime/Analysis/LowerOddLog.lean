/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! # Lower integer ticks for the odd logarithm series -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- At step k the first coordinate approximates S times z^(2k+1),
where z = a/b. The second accumulates the first k terms for
log ((1+z)/(1-z)), each rounded down independently. -/
def lowerOddSteps (S a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (S * a / b, 0)
  | k + 1 =>
    let v := lowerOddSteps S a b k
    (v.1 * a * a / (b * b), v.2 + 2 * v.1 / (2 * k + 1))

private theorem tick_floor {b : ℕ} (hb : 0 < b) (a : ℕ) :
    (↑(a / b) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ (↑(a / b) : ℝ) + 1 := by
  constructor
  · exact (le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hb), mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ a hb).le

private theorem odd_power_tick {a b : ℕ} (hb : 0 < b) {z : ℝ} (he : z = (a : ℝ) / b)
    (hz : z ≤ 1 / 3) (S k : ℕ) :
    let v := lowerOddSteps S a b k
    (v.1 : ℝ) ≤ S * z ^ (2 * k + 1) ∧ S * z ^ (2 * k + 1) ≤ (v.1 : ℝ) + 3 / 2 := by
  induction k with
  | zero =>
    have h := tick_floor hb (S * a)
    simp only [Nat.cast_mul, mul_div_assoc] at h
    simp only [lowerOddSteps, Nat.mul_zero, Nat.zero_add, pow_one, he]
    exact ⟨h.1, h.2.trans (by linarith only)⟩
  | succ k ih =>
    let v := lowerOddSteps S a b k
    have hf := tick_floor (Nat.mul_pos hb hb) (v.1 * a * a)
    have heq : (↑(v.1 * a * a) : ℝ) / ↑(b * b) = v.1 * z ^ 2 := by
      rw [he, div_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ← mul_div_assoc]
      ring
    rw [heq] at hf
    have hz₀ : 0 ≤ z := he.symm ▸ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hsq := pow_le_pow_left₀ hz₀ hz 2
    have h₁ := mul_le_mul_of_nonneg_right ih.1 (sq_nonneg z)
    have h₂ := mul_le_mul_of_nonneg_right ih.2 (sq_nonneg z)
    have he' : S * z ^ (2 * (k + 1) + 1) = S * z ^ (2 * k + 1) * z ^ 2 := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_add, mul_assoc]
    dsimp only [lowerOddSteps]
    rw [he']
    exact
      ⟨hf.1.trans h₁,
        h₂.trans
          (by
            dsimp only [v] at hf; linarith only [hf.2, hsq])⟩

/-- Repeated rounding loses at most four ticks per term for z in [0,1/3].
The power error stays below 3/2 by contraction by z squared. -/
theorem lower_odd_error {a b : ℕ} (hb : 0 < b) {z : ℝ} (he : z = (a : ℝ) / b) (hz : z ≤ 1 / 3)
    (S n : ℕ) :
    let u := (lowerOddSteps S a b n).2
    let t := (S : ℝ) * 2 * ∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * i + 1)
    (u : ℝ) ≤ t ∧ t ≤ (u : ℝ) + 4 * n := by
  induction n with
  | zero =>
    simp only [lowerOddSteps, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero,
      add_zero, le_refl, and_self]
  | succ n ih =>
    let v := lowerOddSteps S a b n
    have hv := odd_power_tick hb he hz S n
    have hf := tick_floor (by exact Nat.succ_pos _ : 0 < 2 * n + 1) (2 * v.1)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hf
    have hd : (0 : ℝ) < 2 * n + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hl := (le_div_iff₀ hd).mp hf.1
    have hu := (div_le_iff₀ hd).mp hf.2
    have hterm :
      (↑(2 * v.1 / (2 * n + 1)) : ℝ) ≤ S * 2 * (z ^ (2 * n + 1) / (2 * n + 1)) ∧
        S * 2 * (z ^ (2 * n + 1) / (2 * n + 1)) ≤ (↑(2 * v.1 / (2 * n + 1)) : ℝ) + 4 := by
      rw [← mul_div_assoc, le_div_iff₀ hd, div_le_iff₀ hd]
      dsimp only [v] at hl hu ⊢
      constructor
      · linarith only [hl, hv.1]
      · linarith only [hu, hv.2, Nat.cast_nonneg (α := ℝ) n]
    dsimp only [lowerOddSteps]
    rw [Nat.cast_add, Finset.sum_range_succ, mul_add, Nat.cast_succ]
    dsimp only [v] at hterm
    exact ⟨add_le_add ih.1 hterm.1, by linarith only [ih.2, hterm.2]⟩

end PseudoPrime.Analysis
