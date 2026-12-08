/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedDecay
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Joining checked windows of the binary spline input -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The residues of two packed words agree through `start + len` digits if they
agree through the first `start` digits and on the following `len` digits. -/
theorem refined_input_prefix_join {a b start len : ℕ}
    (hprefix : a % (2 ^ 128) ^ start = b % (2 ^ 128) ^ start)
    (hwindow : refinedDigitWindow a start len = refinedDigitWindow b start len) :
    a % (2 ^ 128) ^ (start + len) = b % (2 ^ 128) ^ (start + len) := by
  let base : ℕ := 2 ^ 128
  have split (word : ℕ) :
    word % base ^ (start + len) =
      word % base ^ start + base ^ start * (word / base ^ start % base ^ len) := by
    rw [pow_add, ← Nat.mod_mul_right_div_self]
    have hd : base ^ start ∣ base ^ start * base ^ len := dvd_mul_right _ _
    rw [← Nat.mod_mod_of_dvd word hd]
    exact (Nat.mod_add_div _ _).symm
  change a % base ^ start = b % base ^ start at hprefix
  have hwindow' : a / base ^ start % base ^ len = b / base ^ start % base ^ len := by
    simpa only [refinedDigitWindow, Nat.shiftRight_eq_div_pow, pow_mul] using hwindow
  rw [split a, split b, hprefix, hwindow']

/-- A checked prefix of a candidate convolution word. The low `start` digits agree
with the binary spline input, and `seed` is the next spline sample for the recurrence. -/
structure RefinedInputMatch (word start : ℕ) (seed : ℤ) : Prop where
  /-- Agreement with the binary spline input through the first `start` digits. -/
  residue : refinedBinaryInput % (2 ^ 128) ^ start = word % (2 ^ 128) ^ start
  /-- The next sample supplies the starting value of the next block. -/
  sample : refinedSplineSample (start + 1) = seed

/-- Extend agreement to `stop` using the checked recurrence values for the next window.
The last value returned by the recurrence supplies the seed for the following block. -/
theorem RefinedInputMatch.advance {word start len stop : ℕ} {seed next : ℤ}
    (h : RefinedInputMatch word start seed) (hstop : start + len = stop)
    (hstart : 66561 ≤ start + 1) (hend : stop + 1 < 289280)
    (hcheck : refinedPackDecay len seed = (refinedDigitWindow word start len, next)) :
    RefinedInputMatch word stop next := by
  subst stop
  have hpack := refined_pack_decay_eq hstart hend
  rw [h.sample] at hpack
  have hpair := hpack.symm.trans hcheck
  have hwindow :
    refinedDigitWindow refinedBinaryInput start len = refinedDigitWindow word start len := by
    rw [refined_input_window_eq_interval ((Nat.lt_of_succ_lt_succ hend).le)]
    exact congrArg (fun p : ℕ × ℤ ↦ p.1) hpair
  exact ⟨refined_input_prefix_join h.residue hwindow, congrArg (fun p : ℕ × ℤ ↦ p.2) hpair⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
