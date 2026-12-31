/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PackedDigitBlocks
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedDecay
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayRound
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedDecay

/-! # Checking a decay window in short groups of samples -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For nonnegative seeds a single natural division advances the height.
The pair records the shifted digits in sample order and the exact next seed. -/
private def natDecay : ℕ → ℕ → ℕ × ℕ
  | 0, a => (0, a)
  | n + 1, a =>
    let r := natDecay n ((20480 + 40959 * a) / 40961)
    (2000000000000000 + a + (2 ^ 128) * r.1, r.2)

/-- After casting the next seed, the natural recurrence and the rounded
integer recurrence give exactly the same pair for every nonnegative seed. -/
private theorem nat_decay_eq (n a : ℕ) :
    refinedPackDecay n (a : ℤ) = ((natDecay n a).1, ((natDecay n a).2 : ℤ)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n
    ih =>
    have hs : ((a : ℤ) + 2000000000000000).toNat = a + 2000000000000000 := by
      rw [Int.toNat_add (Int.natCast_nonneg _) (by decide), Int.toNat_natCast]
      rfl
    rw [refinedPackDecay, decay_round_nat_eq, ih, hs, Nat.add_comm a, natDecay]

/-- Use natural arithmetic for nonnegative seeds, retaining the original semantics
for negative seeds. Concrete decay certificates all take the first branch. -/
private def decayGroup (n : ℕ) (a : ℤ) : ℕ × ℤ :=
  if 0 ≤ a then
    let r := natDecay n a.toNat
    (r.1, r.2)
  else refinedPackDecay n a

/-- Switching to the bounded natural recurrence preserves the packed group
and its terminal value for any seed. -/
private theorem decay_group_eq (n : ℕ) (a : ℤ) : decayGroup n a = refinedPackDecay n a := by
  unfold decayGroup
  split
  · next h =>
      exact
        (nat_decay_eq n a.toNat).symm.trans (congrArg (refinedPackDecay n) (Int.toNat_of_nonneg h))
  · rfl

/-- Check successive groups of at most 256 shifted heights. Each group starts
at the exact final seed of its predecessor. A nonempty suffix always fails
when the available number of checks is exhausted. -/
def decayWindowCheck (read : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℤ → ℤ → Bool
  | 0, _, len, seed, next => decide (len = 0 ∧ seed = next)
  | fuel + 1, start, len, seed, next =>
    let n := min 256 len
    let r := decayGroup n seed
    decide (r.1 = read start n) && decayWindowCheck read fuel (start + n) (len - n) r.2 next

/-- A successful bounded check verifies the packed decay and its terminal seed.
The local reader must agree with the specified word on each requested window.
Induction uses the exact rounded recurrence with no loss of precision. -/
theorem decay_window_checked {word : ℕ} {read : ℕ → ℕ → ℕ}
    (hr : ∀ i n, refinedDigitWindow word i n = read i n) (fuel : ℕ) {start len : ℕ} {seed next : ℤ}
    (h : decayWindowCheck read fuel start len seed next = true) :
    refinedPackDecay len seed = (refinedDigitWindow word start len, next) := by
  induction fuel generalizing start len seed with
  | zero =>
    rw [decayWindowCheck, decide_eq_true_eq] at h
    rw [h.1, h.2, refinedPackDecay, refinedDigitWindow, pow_zero, Nat.mod_one]
  | succ fuel ih =>
    rw [decayWindowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [decay_group_eq] at h
    have ht := ih h.2
    have he := Nat.add_sub_of_le (min_le_right 256 len)
    conv_lhs =>
      arg 1
      rw [← he]
    rw [refined_pack_decay_append]
    dsimp only
    rw [ht, h.1, ← hr, ← digit_window_append, he]

end PseudoPrime.PrimeTestBounds.MillerRabin
