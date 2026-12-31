/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveSigns
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCurvature
import PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneSums
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveBudgetStream
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCellDeriv

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGuardedBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedDigitBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow

/-! # Recover the positive mass sum from packed coefficient blocks -/

noncomputable section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Decode one complete block. The positive coefficient bound guarantees
the residue gives the exact sum before any next block is considered. -/
private def headTotal (xs : List ℕ) : ℤ :=
  let w := splineBlockWindow xs 0 1024
  ((w % (2 ^ 128 - 1) : ℕ) - (1024 : ℤ) * 2 ^ 127) % (2 ^ 128 - 1)

/-- Sum successive aligned blocks in one pass, dropping each block once. -/
private def alignedTotal : ℕ → List ℕ → ℤ
  | 0, _ => 0
  | n + 1, xs => headTotal xs + alignedTotal n (xs.drop 1)

/-- Check the aligned integer total independently of the three leading values. -/
private theorem check_aligned :
    alignedTotal 500 (coefficientBlocks.drop 65) = 1124066230128826985449447458227291091086 := by
  decide +kernel

/-- The linear scan visits precisely n consecutive blocks. Reindex the
tail by one to replace repeated indexed lookups with a single traversal. -/
private theorem aligned_total_eq (xs : List ℕ) (n : ℕ) :
    alignedTotal n xs = ∑ k ∈ Finset.range n, headTotal (xs.drop k) := by
  induction n generalizing xs with
  | zero => rw [alignedTotal, Finset.sum_range_zero]
  | succ n ih =>
    rw [alignedTotal, ih, Finset.sum_range_succ', List.drop_zero, add_comm]
    refine congrArg (· + headTotal xs) (Finset.sum_congr rfl ?_)
    intro k _
    rw [List.drop_drop, Nat.add_comm]

/-- In a block-aligned 1024-entry window the displacement is zero.
Only one coefficient block is needed for the modular sum. -/
private theorem head_total_eq (k : ℕ) :
    headTotal (coefficientBlocks.drop k) = refinedCheckedCoeffSum (k * 1024) 1024 := by
  unfold headTotal refinedCheckedCoeffSum coefficientWindow splineBlockWindow
  rw [Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide : 0 < 1024)]
  rfl

/-- Reassemble the aligned range from 500 separately decoded totals.
Each row of the partition meets the positive nonwrapping condition. -/
private theorem positive_aligned_eq :
    (∑ i ∈ Finset.range 512000, refinedSplineConvCoeff (66560 + i)) =
      alignedTotal 500 (coefficientBlocks.drop 65) := by
  rw [show (512000 : ℕ) = 500 * 1024 from rfl, sum_range_blocks, aligned_total_eq]
  refine Finset.sum_congr rfl (fun b hb ↦ ?_)
  have hh : b + 1 ≤ 500 := Finset.mem_range.mp hb
  have he : (66560 + b * 1024) + 1024 ≤ 578560 := by
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right 1024 hh) 66560
  have hs : 66557 ≤ 66560 + b * 1024 := (by decide : 66557 ≤ 66560).trans (Nat.le_add_right _ _)
  rw [List.drop_drop, head_total_eq, Nat.add_mul, show (65 : ℕ) * 1024 = 66560 from rfl,
    refined_checked_coeff_sum_eq hs he (by decide)]
  exact Finset.sum_congr rfl (fun i _ ↦ congrArg refinedSplineConvCoeff (Nat.add_assoc _ _ _).symm)

/-- Move three initial entries outside a sum whose last three entries vanish.
Split the same range at n and at three. -/
private theorem shift_three_zeros (f : ℕ → ℤ) (n : ℕ) (h₀ : f n = 0) (h₁ : f (n + 1) = 0)
    (h₂ : f (n + 2) = 0) :
    (∑ i ∈ Finset.range n, f i) = f 0 + f 1 + f 2 + ∑ i ∈ Finset.range n, f (3 + i) := by
  have h := Finset.sum_range_add f n 3
  rw [Nat.add_comm n 3, Finset.sum_range_add] at h
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, h₀, h₁, h₂,
    add_zero] using h.symm

/-- Peel off the three already certified controls and pad the aligned range
with three zero coefficients. The total is unchanged. -/
private theorem positive_coeff_sum_eq :
    (∑ i ∈ Finset.range 512000, refinedSplineConvCoeff (66557 + i)) =
      1124097799705520520836201757811081315721 := by
  rw [shift_three_zeros (fun i ↦ refinedSplineConvCoeff (66557 + i)) 512000
      (refined_conv_right_zero (by decide : 578556 < 578557))
      (refined_conv_right_zero (by decide : 578556 < 578558))
      (refined_conv_right_zero (by decide : 578556 < 578559))]
  simp only [← Nat.add_assoc, Nat.reduceAdd, positive_coeff_66557, positive_coeff_66558,
    positive_coeff_66559, positive_aligned_eq, check_aligned]
  decide +kernel

/-- For four nonnegative coefficients, absolute Bernstein mass is a weighted sum. -/
private theorem positive_weights {j : ℕ} (hj : 66557 ≤ j) (he : j + 3 < 578560) :
    refinedPosMassNumerator (refinedSplineControls (j + 3)) =
      refinedSplineConvCoeff j + 11 * refinedSplineConvCoeff (j + 1) +
        11 * refinedSplineConvCoeff (j + 2) +
        refinedSplineConvCoeff (j + 3) := by
  have hp (k : ℕ) (hk : k ≤ 3) : 0 ≤ refinedSplineConvCoeff (j + k) :=
    refined_positive_coeff_nonneg (hj.trans (Nat.le_add_right _ _))
      ((Nat.add_le_add_left hk _).trans_lt he)
  rw [refined_spline_controls_eq]
  have h (k : ℕ) :
    (if k + 3 < 3 then 0 else refinedSplineConvCoeff (k + 3 - 3)) = refinedSplineConvCoeff k := by
    simp only [ite_eq_right (not_lt_of_ge (Nat.le_add_left 3 k)), Nat.add_sub_cancel]
  simp only [Nat.add_right_comm j 3 1, Nat.add_right_comm j 3 2, h]
  exact
    positive_mass_of_nonneg (hp 0 (by decide)) (hp 1 (by decide)) (hp 2 (by decide))
      (hp 3 (by decide))

public section

/-- The exact positive absolute-mass numerator over all complete positive cells. -/
theorem refined_positive_mass_certified :
    (∑ k ∈ Finset.range 512000, refinedPosMassNumerator (refinedSplineControls (66560 + k))) =
      26977968377985247546105099749196418409666 := by
  have hterm (k : ℕ) (hk : k < 512000) :
    refinedPosMassNumerator (refinedSplineControls (66560 + k)) =
      refinedSplineConvCoeff (66557 + k) + 11 * refinedSplineConvCoeff (66557 + (k + 1)) +
        11 * refinedSplineConvCoeff (66557 + (k + 2)) +
        refinedSplineConvCoeff (66557 + (k + 3)) := by
    rw [show 66560 + k = 66557 + k + 3 from Nat.add_right_comm 66557 3 k]
    have he : 66557 + k + 3 < 578560 := by
      rw [Nat.add_right_comm]
      exact Nat.add_lt_add_left hk 66560
    simpa only [Nat.add_assoc] using positive_weights (Nat.le_add_right 66557 k) he
  rw [Finset.sum_congr rfl (fun k hk ↦ hterm k (Finset.mem_range.mp hk))]
  rw [mass_sum_shifts (fun k ↦ refinedSplineConvCoeff (66557 + k)), positive_coeff_sum_eq]
  simp only [Nat.reduceAdd, positive_coeff_66557, positive_coeff_66558, positive_coeff_66559,
    refined_conv_right_zero (by decide : 578556 < 578557),
    refined_conv_right_zero (by decide : 578556 < 578558),
    refined_conv_right_zero (by decide : 578556 < 578559)]
  decide +kernel

/-- Exact curvature and absolute-mass numerators for all 512,000 complete positive cells. -/
theorem refined_positive_budgets_certified :
    (∑ k ∈ Finset.range 512000, refinedPosCostInt (66560 + k),
        ∑ k ∈ Finset.range 512000, refinedPosMassNumerator (refinedSplineControls (66560 + k))) =
      (3244573387489638325410718744782, 26977968377985247546105099749196418409666) :=
  congrArg₂ Prod.mk refined_positive_curvature_certified refined_positive_mass_certified

end

end PseudoPrime.PrimeTestBounds.MillerRabin
