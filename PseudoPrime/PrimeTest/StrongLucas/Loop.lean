/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.Lucas.Spec

/-! # Shared Strong Lucas doubling scan -/

@[expose] public section

namespace PseudoPrime.PrimeTest

/-- Scan consecutive Lucas doubling states. The inputs represent V and Q^m;
zero is checked before updating, and the last failed check performs no doubling. -/
def lucasVScan (n : ℕ) (v q : ZMod n) : ℕ → Bool
  | 0 => false
  | s + 1 =>
    (v == 0) ||
      (match s with
      | 0 => false
      | k + 1 => lucasVScan n (v ^ 2 - 2 * q) (q ^ 2) (k + 1))

/--
A scan of length `s + 1` checks the current `v` for zero, then scans the doubled state.
For arbitrary modular `v`, `q`, the tail uses `(v^2 - 2q, q^2)` for `s` checks.
Case analysis on `s` proves the equation by reflexivity, including the optimized zero-tail case.
This equation exposes the recursive invariant used to characterize all tested Lucas indices.
-/
theorem lucasVScan_step (n : ℕ) (v q : ZMod n) (s : ℕ) :
    lucasVScan n v q (s + 1) = ((v == 0) || lucasVScan n (v ^ 2 - 2 * q) (q ^ 2) s) := by
  cases s <;> rfl

/--
Squaring the modular image of `Q^d` equals the image of `Q^(2d)`.
The signed integer parameter `Q`, natural modulus `n`, and exponent `d` are arbitrary.
The proof rewrites integer casting, powers, and exponent multiplication.
It maintains the shared `Q`-power component in the Lucas doubling scan invariant.
-/
theorem lucasQPow_double (n : ℕ) (Q : ℤ) (d : ℕ) :
    (lucasQPow Q d : ZMod n) ^ 2 = (lucasQPow Q (2 * d) : ZMod n) := by
  simp only [lucasQPow, Int.cast_pow, pow_mul, Nat.mul_comm 2 d]

/-- Starting from index d, the scan checks exactly V at d * 2^r for r < s.
The proof transports both state components through the Lucas doubling identity. -/
theorem lucasVScan_spec (n : ℕ) (P Q : ℤ) (d s : ℕ) :
    lucasVScan n (lucasVZMod n P Q d) (lucasQPow Q d) s = true ↔
      ∃ r < s, lucasVZMod n P Q (d * 2 ^ r) = 0 := by
  induction s generalizing d with
  | zero => simp only [lucasVScan, Bool.false_eq_true, Nat.not_lt_zero, false_and, exists_false]
  | succ s
    ih =>
    rw [lucasVScan_step, Bool.or_eq_true, beq_iff_eq, ← lucasVZMod_two_mul, lucasQPow_double, ih,
      Nat.exists_lt_succ_left]
    simp only [pow_zero, mul_one, pow_succ]
    have heq : ∀ r : ℕ, 2 * d * 2 ^ r = d * (2 ^ r * 2) := by
      intro r
      ring
    simp only [heq]

end PseudoPrime.PrimeTest
