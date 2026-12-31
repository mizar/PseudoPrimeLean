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
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleGroups
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleMassCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedClipMassCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCoefficientReads
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCoefficientProof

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
  rw [← mass_tick_interval_eq h, refinedSamplePackedCheck, sampled_horner_eq]
  exact
    refined_sample_horner_contains
      (congrArg (fun word ↦ refinedDigitWindow word start len) refined_computed_input_eq) hend hz

/-- Taking the nonnegative part commutes with the common factor four. -/
private theorem clipped_weight_eq (a : ℤ) : max 0 (4 * a) = 4 * (a.toNat : ℤ) := by
  rw [Int.toNat_eq_max, mul_max_of_nonneg _ _ (by decide : (0 : ℤ) ≤ 4), mul_zero, max_comm]

/-- Positive parts and the four unit widths give the original signed
interval for every control tuple. No cancellation is rounded. -/
private theorem clip_ticks_eq (a b c d : ℤ) :
    tickInterval (clipTicks a b c d) = clipRow (a, b, c, d) := by
  have hA : 0 ≤ refinedMassMomentA.lower := by decide
  have hB : 0 ≤ refinedMassMomentB.lower := by decide
  have hC : 0 ≤ refinedMassMomentC.lower := by decide
  have hD : 0 ≤ refinedMassMomentD.lower := by decide
  simp only [clipRow, Analysis.IntegerInterval.scale, Analysis.IntegerInterval.add,
    ite_eq_left (le_max_left _ _)]
  simp only [tickInterval, clipTicks, Int.natCast_add, Int.natCast_mul, Nat.cast_ofNat,
    Int.toNat_of_nonneg hA, Int.toNat_of_nonneg hB, Int.toNat_of_nonneg hC, Int.toNat_of_nonneg hD,
    clipped_weight_eq, show refinedMassMomentA.upper = refinedMassMomentA.lower + 1 from rfl,
    show refinedMassMomentB.upper = refinedMassMomentB.lower + 1 from rfl,
    show refinedMassMomentC.upper = refinedMassMomentC.lower + 1 from rfl,
    show refinedMassMomentD.upper = refinedMassMomentD.lower + 1 from rfl]
  congr 1 <;> ring

/-- Adding the nonnegative width cannot decrease the upper endpoint. -/
private theorem clip_ticks_le (a b c d : ℤ) : (clipTicks a b c d).1 ≤ (clipTicks a b c d).2 := by
  exact Nat.le_add_right _ _

/-- At the mass scale the cast of the tick product is the signed rounded
product for every ordered nonnegative suffix. -/
private theorem mass_tick_product {t : ℕ × ℕ} (ht : t.1 ≤ t.2) :
    tickInterval
        (tickProduct refinedMassScale.toNat refinedMassRatio.lower.toNat
          refinedMassRatio.upper.toNat t) =
      Analysis.roundedProduct refinedMassScale refinedMassRatio (tickInterval t) := by
  exact
    tick_product_eq (by decide : 0 < refinedMassScale.toNat)
      (by decide : refinedMassRatio.lower.toNat ≤ refinedMassRatio.upper.toNat) ht

/-- The tick recurrence preserves order and computes the same endpoints
as the coefficient fold, including the three padded initial coefficients. -/
private theorem clip_tick_fold_eq (a b c : ℤ) (xs : List ℤ) {acc : ℕ × ℕ} (ha : acc.1 ≤ acc.2) :
    (clipTickFold a b c xs acc).1 ≤ (clipTickFold a b c xs acc).2 ∧
      tickInterval (clipTickFold a b c xs acc) =
        refinedClipCoeffFold a b c xs (tickInterval acc) := by
  induction xs generalizing a b c with
  | nil => exact ⟨ha, rfl⟩
  | cons d ds ih =>
    obtain ⟨hle, he⟩ := ih b c d
    have hr : refinedMassRatio.lower.toNat ≤ refinedMassRatio.upper.toNat := by decide
    rw [clipTickFold, refinedClipCoeffFold]
    refine ⟨Nat.add_le_add (clip_ticks_le _ _ _ _) (tick_product_le hr hle), ?_⟩
    rw [controlsFromCoeffs, ← clip_ticks_eq, ← he, ← mass_tick_product hle]
    simp only [tickInterval, Analysis.IntegerInterval.add, Int.natCast_add]

/-- The guarded evaluator agrees with the signed fold for all incoming
intervals, by the tick invariant in the fast branch. -/
private theorem local_clip_eq (a b c : ℤ) (xs : List ℤ) (acc : Analysis.IntegerInterval) :
    localClip a b c xs acc = refinedClipCoeffFold a b c xs acc := by
  unfold localClip
  split
  · rename_i h
    rw [(clip_tick_fold_eq a b c xs (acc := (acc.lower.toNat, acc.upper.toNat))
          (Int.toNat_le_toNat h.2)).2,
      tick_interval_toNat h.1 h.2]
  · rfl

/-- The local signed coefficients give the correct outward Horner interval
for the clipping score, including the first three padded entries. -/
private theorem refined_clip_packed_contains {start len : ℕ} (hstart : start = 0 ∨ 3 ≤ start)
    {acc : Analysis.IntegerInterval} {z : ℝ} (hz : acc.Contains refinedMassScale z) :
    (refinedClipPackedCheck start len acc).Contains refinedMassScale
      (refinedClipWeight start len + Real.exp (-(1 / 20480 : ℝ)) ^ len * z) := by
  rcases hstart with rfl | hstart
  · have h := refined_clip_coeff_fold_contains (start := 0) (len := len) hz
    rw [refinedClipPackedCheck, ite_eq_left rfl, local_clip_eq, coefficient_list_eq]
    simpa only [clipPaddedCoeff, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ite_true,
      ite_eq_right (not_lt_of_ge (Nat.le_add_left 3 _)), Nat.add_sub_cancel] using h
  · have hlist :
      (List.ofFn fun i : Fin (len + 3) ↦ refinedSplineConvCoeff (start - 3 + i.val)) =
        List.ofFn fun i : Fin (len + 3) ↦ clipPaddedCoeff (start + i.val) := by
      apply congrArg List.ofFn
      funext i
      simp only [clipPaddedCoeff, ite_eq_right (not_lt_of_ge (hstart.trans (Nat.le_add_right _ _))),
        Nat.sub_add_comm hstart]
    rw [refinedClipPackedCheck, ite_eq_right ((by decide : 0 < 3).trans_le hstart).ne',
      coefficient_list_eq, hlist, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    simpa only [local_clip_eq, Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.add_assoc] using
      refined_clip_coeff_fold_contains (start := start) (len := len) hz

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
