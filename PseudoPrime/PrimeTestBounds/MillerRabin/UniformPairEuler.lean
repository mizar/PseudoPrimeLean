/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import Mathlib.Data.Rat.Cast.Order

/-! # Local Euler denominators for the three Jacobi pairs -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Three local signs determine the denominator of the unramified Euler factor. -/
public theorem pair_euler_denominator (a b c x : ℂ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    (1 - x) * (1 - a * b * x) * (1 - a * c * x) * (1 - b * c * x) =
      if a = b ∧ b = c then (1 - x) ^ 4 else (1 - x ^ 2) ^ 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num only [and_self, true_and, false_and, and_false, ite_true, ite_false] <;> ring

/-- At a prime dividing one conductor factor, only the other pair remains. -/
public theorem pair_ramified_euler_denominator (b c x : ℂ)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    (1 - x) * (1 - b * c * x) = if b = c then (1 - x) ^ 2 else 1 - x ^ 2 := by
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num only [ite_true, ite_false] <;> ring

/-- Coefficients of the local binomial expansion of `(1 - x)⁻ᵃ`,
defined by the ratio of successive coefficients. -/
public def eulerBinomial (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => eulerBinomial a k * ((a + k) / (k + 1))

/-- Exponents between zero and one give local coefficients between zero and one. -/
public theorem euler_binomial_mem {a : ℚ} (ha : a ∈ Set.Icc 0 1) (k : ℕ) :
    eulerBinomial a k ∈ Set.Icc 0 1 := by
  induction k with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ k ih =>
    have hd : 0 < (k : ℚ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos
    have hn := add_nonneg ha.1 (Nat.cast_nonneg (α := ℚ) k)
    have hr := (div_le_one hd).2 (by linarith only [ha.2] : a + k ≤ (k : ℚ) + 1)
    exact ⟨mul_nonneg ih.1 (div_nonneg hn hd.le),
      (mul_le_mul_of_nonneg_right ih.2 (div_nonneg hn hd.le)).trans
      (by simpa only [one_mul] using hr)⟩

/-- The split unramified factor has coefficient one at every degree. -/
public theorem euler_binomial_one (k : ℕ) : eulerBinomial 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hd : 0 < (k : ℚ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos
    rw [eulerBinomial, ih, one_mul, add_comm 1, div_self hd.ne']

/-- The even-degree expansion for a factor in the square of the local variable
retains the same coefficient bounds, with zero at odd degrees. -/
public theorem euler_even_binomial_mem {a : ℚ} (ha : a ∈ Set.Icc 0 1) (k : ℕ) :
    (if 2 ∣ k then eulerBinomial a (k / 2) else 0) ∈ Set.Icc 0 1 := by
  split
  · exact euler_binomial_mem ha _
  · exact ⟨le_rfl, zero_le_one⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
