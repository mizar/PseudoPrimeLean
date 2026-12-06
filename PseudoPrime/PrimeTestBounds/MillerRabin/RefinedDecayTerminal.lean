/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedDecay
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedDecay
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Verify a decay interval by computing its terminal sample alone -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Advance the rounded decay recurrence without constructing packed digits. -/
def refinedDecayTerminal : ℕ → ℤ → ℤ
  | 0, seed => seed
  | n + 1, seed => refinedDecayTerminal n (refinedRoundQuotient (40959 * seed) 40961)

/-- Checking the terminal value of the recurrence certifies the second
projection of the packed interval computation. -/
theorem refined_pack_decay_terminal (n : ℕ) (seed : ℤ) :
    (refinedPackDecay n seed).2 = refinedDecayTerminal n seed := by
  induction n generalizing seed with
  | zero => rfl
  | succ n ih =>
    rw [refinedPackDecay, refinedDecayTerminal]
    exact ih _

/-- The terminal sample for two adjacent intervals is obtained by passing
the first interval's terminal sample to the second. -/
theorem refined_decay_terminal_append (m n : ℕ) (seed : ℤ) :
    refinedDecayTerminal (m + n) seed =
      refinedDecayTerminal n (refinedDecayTerminal m seed) := by
  induction m generalizing seed with
  | zero => simp only [Nat.zero_add, refinedDecayTerminal]
  | succ m ih =>
    rw [Nat.succ_add, refinedDecayTerminal, refinedDecayTerminal]
    exact ih _

/-- A terminal-value certificate determines the final sample of an interval
while leaving the packed digits represented by the original computation. -/
theorem refined_decay_interval_of_terminal {start len : ℕ} {seed last : ℤ}
    (hStart : 66561 ≤ start + 1) (hEnd : start + len + 1 < 289280)
    (hSeed : refinedSplineSample (start + 1) = seed)
    (hLast : refinedDecayTerminal len seed = last) :
    (refinedPackInterval start len, refinedSplineSample (start + len + 1)) =
      ((refinedPackDecay len seed).1, last) := by
  have h := refined_pack_decay_eq (start := start) (n := len) hStart hEnd
  rw [hSeed] at h
  exact h.symm.trans (Prod.ext rfl ((refined_pack_decay_terminal len seed).trans hLast))

/-- Packing just one sample gives its shifted nonnegative digit. -/
theorem refined_pack_interval_singleton (start : ℕ) :
    refinedPackInterval start 1 = (refinedSplineSample (start + 1) + 2000000000000000).toNat := by
  unfold refinedPackInterval
  rw [List.ofFn_succ, List.ofFn_zero, Nat.ofDigits_cons, Nat.ofDigits_nil]
  simp only [Fin.val_zero, Nat.add_zero, mul_zero]

end PseudoPrime.PrimeTestBounds.MillerRabin
