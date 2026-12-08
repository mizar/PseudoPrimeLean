/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMassPackedEval
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMassPackedEval
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedInputCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow

/-! # Soundness and composition of the two checked mass evaluations -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A fixed-point Horner block maps any suffix score enclosed by `incoming`
to an enclosure in `outgoing` after prepending the specified weighted interval. -/
def RefinedMassTickBlock (weight : ℕ → ℕ → ℝ) (start len : ℕ)
    (incoming outgoing : Analysis.IntegerInterval) : Prop :=
  ∀ {z : ℝ},
    incoming.Contains refinedMassScale z →
      outgoing.Contains refinedMassScale (weight start len + Real.exp (-(1 / 20480 : ℝ)) ^ len * z)

/-- Equality of the integer endpoint pair determines the interval. -/
private theorem mass_tick_interval_eq {a b : Analysis.IntegerInterval}
    (h : (a.lower, a.upper) = (b.lower, b.upper)) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- A checked packed window encloses the weighted sample sum for that
window using the given suffix interval. -/
theorem refined_sample_packed_checked {start len : ℕ} (hend : start + len ≤ 289279)
    {acc out : Analysis.IntegerInterval}
    (h :
       (let actual := refinedSamplePackedCheck start len acc
        (actual.lower, actual.upper)) =
        (out.lower, out.upper)) :
    RefinedMassTickBlock refinedSampleWeight start len acc out := by
  intro z hz
  rw [← mass_tick_interval_eq h, refinedSamplePackedCheck]
  exact
    refined_sample_horner_contains
      (congrArg (fun word ↦ refinedDigitWindow word start len) refined_computed_input_eq) hend hz

/-- Decoding the coefficients of the computed prefix gives the correct
outward Horner interval for the clipping score. -/
private theorem refined_clip_packed_contains {start len : ℕ} (hstart : start = 0 ∨ 3 ≤ start)
    {acc : Analysis.IntegerInterval} {z : ℝ} (hz : acc.Contains refinedMassScale z) :
    (refinedClipPackedCheck start len acc).Contains refinedMassScale
      (refinedClipWeight start len + Real.exp (-(1 / 20480 : ℝ)) ^ len * z) := by
  let n := start + len + 1
  have hword : refinedBinaryInput % (2 ^ 128) ^ n = computedSampleWord % (2 ^ 128) ^ n :=
    congrArg (fun word ↦ word % (2 ^ 128) ^ n) refined_computed_input_eq
  rcases hstart with rfl | hstart
  · rw [refinedClipPackedCheck, ite_eq_left rfl]
    have hlen : 1 + len ≤ n := by simp only [n, Nat.zero_add, Nat.add_comm 1 len, le_refl]
    exact refined_clip_stream_initial_contains hword hlen hz
  · rw [refinedClipPackedCheck, ite_eq_right ((by decide : 0 < 3).trans_le hstart).ne']
    have hminus : start - 3 + (len + 3) = start + len := by
      rw [Nat.add_comm len 3, ← Nat.add_assoc, Nat.sub_add_cancel hstart]
    have hs : start - 3 + (len + 3) ≤ n := hminus.le.trans (Nat.le_succ _)
    have hl : start - 3 - 289278 + (len + 3) ≤ n :=
      (Nat.add_le_add_right (Nat.sub_le _ _) _).trans hs
    have hh : min (start - 3) 289278 + 1 + (len + 3) ≤ n := by
      refine (Nat.add_le_add_right (Nat.add_le_add_right (min_le_left _ _) _) _).trans ?_
      rw [Nat.add_right_comm (start - 3), hminus]
    exact refined_clip_stream_contains hstart hword hs hl hh hz

/-- A checked convolution window supplies the real clipping-score block. -/
theorem refined_clip_packed_checked {start len : ℕ} (hstart : start = 0 ∨ 3 ≤ start)
    {acc out : Analysis.IntegerInterval}
    (h :
       (let actual := refinedClipPackedCheck start len acc
        (actual.lower, actual.upper)) =
        (out.lower, out.upper)) :
    RefinedMassTickBlock refinedClipWeight start len acc out := by
  intro z hz
  rw [← mass_tick_interval_eq h]
  exact refined_clip_packed_contains hstart hz

/-- Compose adjacent checked Horner blocks using additivity of their weighted sums. -/
theorem refined_mass_tick_append {weight : ℕ → ℕ → ℝ} {start m n : ℕ}
    {incoming middle outgoing : Analysis.IntegerInterval}
    (hWeight :
      weight start (m + n) =
        weight start m + Real.exp (-(1 / 20480 : ℝ)) ^ m * weight (start + m) n)
    (hl : RefinedMassTickBlock weight start m middle outgoing)
    (hr : RefinedMassTickBlock weight (start + m) n incoming middle) :
    RefinedMassTickBlock weight start (m + n) incoming outgoing := by
  intro z hz
  simpa only [hWeight, pow_add, mul_add, mul_assoc, add_assoc] using hl (hr hz)

/-- A full checked block started at zero encloses its weighted sum. -/
theorem refined_mass_tick_finish {weight : ℕ → ℕ → ℝ} {start len : ℕ}
    {out : Analysis.IntegerInterval} (h : RefinedMassTickBlock weight start len ⟨0, 0⟩ out) :
    out.Contains refinedMassScale (weight start len) := by
  have hz : (⟨0, 0⟩ : Analysis.IntegerInterval).Contains refinedMassScale 0 := by
    simp only [Analysis.IntegerInterval.Contains, Int.cast_zero, zero_div, le_refl, and_self]
  simpa only [mul_zero, add_zero] using h hz

end PseudoPrime.PrimeTestBounds.MillerRabin
