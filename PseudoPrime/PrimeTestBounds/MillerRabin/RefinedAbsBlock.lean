/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

public import Mathlib.Tactic

/-! # Block certificates for spline variation and absolute heights -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Advance one grid point, using the rounded recurrence on the decay region. -/
def refinedAbsNext (i : ℕ) (a : ℤ) : ℤ :=
  if i < 66561 ∨ 289279 ≤ i then refinedSplineSample (i + 1)
  else refinedRoundQuotient (40959 * a) 40961

/-- A step from the declared height reproduces the declared next height. -/
theorem refined_abs_next_eq (i : ℕ) :
    refinedAbsNext i (refinedSplineSample i) = refinedSplineSample (i + 1) := by
  unfold refinedAbsNext
  split_ifs with h
  · rfl
  · have hc := not_or.mp h
    exact
      (refined_spline_sample_decay (Nat.le_of_not_gt hc.1)
          (Nat.succ_lt_succ (Nat.lt_of_not_ge hc.2))).symm

/-- Evaluate the two absolute sums on consecutive cells and return the next
height for the adjoining block. -/
def refinedAbsBlock (i : ℕ) (a : ℤ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (0, 0, a)
  | n + 1 =>
    let b := refinedAbsNext i a
    let tail := refinedAbsBlock (i + 1) b n
    (|b - a| + tail.1, |a| + |b| + tail.2.1, tail.2.2)

/-- Evaluation from the declared starting height equals the two finite sums
and returns the declared height at the next block boundary. -/
theorem refined_abs_block_eq (i n : ℕ) :
    refinedAbsBlock i (refinedSplineSample i) n =
      (∑ j ∈ Finset.range n, |refinedSplineSample (i + j + 1) - refinedSplineSample (i + j)|,
        ∑ j ∈ Finset.range n, (|refinedSplineSample (i + j)| + |refinedSplineSample (i + j + 1)|),
        refinedSplineSample (i + n)) := by
  induction n generalizing i with
  | zero => simp only [refinedAbsBlock, Finset.sum_range_zero, Nat.add_zero]
  | succ n ih =>
    rw [refinedAbsBlock, refined_abs_next_eq]
    dsimp only
    rw [ih, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_right_comm i 1, Nat.add_assoc]
    congr 1 <;> ac_rfl

/-- Concatenation adds the two sums separately and carries the terminal height. -/
theorem refined_abs_block_append (i m n : ℕ) (a : ℤ) :
    refinedAbsBlock i a (m + n) =
      let p := refinedAbsBlock i a m
      let q := refinedAbsBlock (i + m) p.2.2 n
      (p.1 + q.1, p.2.1 + q.2.1, q.2.2) := by
  induction m generalizing i a with
  | zero => simp only [refinedAbsBlock, Nat.add_zero, zero_add]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, refinedAbsBlock, refinedAbsBlock]
    dsimp only
    rw [ih]
    simp only [Nat.add_right_comm i 1, add_assoc]

/-- Join two evaluated blocks using their common endpoint height. -/
theorem refined_abs_block_join {i m n : ℕ} {a b c v w s t : ℤ}
    (h₁ : refinedAbsBlock i a m = (v, s, b)) (h₂ : refinedAbsBlock (i + m) b n = (w, t, c)) :
    refinedAbsBlock i a (m + n) = (v + w, s + t, c) := by
  rw [refined_abs_block_append, h₁]
  dsimp only
  rw [h₂]

end PseudoPrime.PrimeTestBounds.MillerRabin
