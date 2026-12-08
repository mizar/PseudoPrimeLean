/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.Basic

/-! # Balanced extraction of packed convolution digits -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Extract `n` little-endian digits of `word` in base `B`.
Each recursive split restricts the integer to the digits required by
that branch. Small leaves use the individual digit formula. -/
def unpackSplineDigits (B : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, n, word => (List.range n).map (fun i ↦ word / B ^ i % B)
  | fuel + 1, n, word =>
    let m := n / 2
    let split := B ^ m
    unpackSplineDigits B fuel m (word % split) ++ unpackSplineDigits B fuel (n - m) (word / split)

/-- Restricting a word to its first `m` digits does not change
the digit at index `i < m`. -/
private theorem unpack_low_digit (B word : ℕ) {i m : ℕ} (h : i < m) :
    word % B ^ m / B ^ i % B = word / B ^ i % B := by
  have hm : i + (m - i) = m := Nat.add_sub_of_le (Nat.le_of_lt h)
  rw [← hm, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  simpa only [Nat.pow_one] using Nat.pow_dvd_pow B (Nat.succ_le_of_lt (Nat.sub_pos_of_lt h))

/-- The balanced extraction produces exactly the digits of the direct
division and remainder formula, in the same order. -/
theorem unpack_spline_digits_eq (B fuel n word : ℕ) :
    unpackSplineDigits B fuel n word = (List.range n).map (fun i ↦ word / B ^ i % B) := by
  induction fuel generalizing n word with
  | zero => rfl
  | succ fuel ih =>
    let m := n / 2
    have hm : m ≤ n := Nat.div_le_self _ _
    rw [unpackSplineDigits]
    change
      unpackSplineDigits B fuel m (word % B ^ m) ++
          unpackSplineDigits B fuel (n - m) (word / B ^ m) =
        _
    rw [ih, ih]
    have hr : List.range n = List.range m ++ (List.range (n - m)).map (m + ·) := by
      calc
        _ = List.range (m + (n - m)) := congrArg List.range (Nat.add_sub_of_le hm).symm
        _ = _ := List.range_add
    rw [hr, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro i hi
      exact unpack_low_digit B word (List.mem_range.mp hi)
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, Nat.div_div_eq_div_mul, Nat.pow_add]

end PseudoPrime.PrimeTestBounds.MillerRabin
