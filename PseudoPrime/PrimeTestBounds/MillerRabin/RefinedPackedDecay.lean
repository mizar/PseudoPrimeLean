/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Pack verified intervals of spline decay samples -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Pack a block of decay samples and return the first sample after the block. -/
def refinedPackDecay : ℕ → ℤ → ℕ × ℤ
  | 0, seed => (0, seed)
  | n + 1, seed =>
    let next := refinedPackDecay n (refinedRoundQuotient (40959 * seed) 40961)
    ((seed + 2000000000000000).toNat + (2 ^ 128) * next.1, next.2)

/-- A decay block produces the exact packed interval and the seed for the next block. -/
theorem refined_pack_decay_eq {start n : ℕ} (hStart : 66561 ≤ start + 1)
    (hEnd : start + n + 1 < 289280) :
    refinedPackDecay n (refinedSplineSample (start + 1)) =
      (refinedPackInterval start n, refinedSplineSample (start + n + 1)) := by
  induction n generalizing start with
  | zero =>
    simp only [refinedPackDecay, refinedPackInterval, List.ofFn_zero, Nat.ofDigits_nil,
      Nat.add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm start n 1] at hEnd
    have hnextLt := (Nat.succ_le_succ (Nat.le_add_right (start + 1) n)).trans_lt hEnd
    have hNext := refined_spline_sample_decay hStart hnextLt
    have hTail := ih (start := start + 1) (Nat.le_succ_of_le hStart) hEnd
    rw [refinedPackDecay, ← hNext, hTail]
    rw [refinedPackInterval, refinedPackInterval, List.ofFn_succ, Nat.ofDigits_cons]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.add_left_comm, Nat.add_comm]

/-- Adjacent decay blocks concatenate their digits and pass along the
sample immediately after the joined interval. -/
theorem refined_pack_decay_append (m n : ℕ) (seed : ℤ) :
    refinedPackDecay (m + n) seed =
      let left := refinedPackDecay m seed
      let right := refinedPackDecay n left.2
      (left.1 + (2 ^ 128) ^ m * right.1, right.2) := by
  induction m generalizing seed with
  | zero => simp only [Nat.zero_add, refinedPackDecay, pow_zero, one_mul]
  | succ m ih =>
    rw [Nat.succ_add, refinedPackDecay, refinedPackDecay, ih]
    rw [pow_succ' (2 ^ 128) m]
    simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

/-- The certified cubic samples and the decay samples concatenate to
the input used by binary convolution. -/
theorem refined_binary_input_of_intervals {cubic decay : ℕ}
    (hc : refinedPackInterval 0 66560 = cubic) (hd : refinedPackInterval 66560 222719 = decay) :
    refinedBinaryInput = cubic + (2 ^ 128) ^ 66560 * decay := by
  rw [refined_binary_input_eq_interval, show (289279 : ℕ) = 66560 + 222719 by decide,
    refined_pack_interval_add, Nat.zero_add, hc, hd]

end PseudoPrime.PrimeTestBounds.MillerRabin
