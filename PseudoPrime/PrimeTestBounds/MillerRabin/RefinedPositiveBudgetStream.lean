/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveMassBlocks
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCurvatureWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedLocalControlWindow

/-! # Shared convolution window for positive curvature and mass -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The four Bernstein controls of the cell with convolution coefficients
`a, b, c, d` in order. -/
private def positiveControls (a b c d : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (a + 4 * b + c, 4 * b + 2 * c, 2 * b + 4 * c, b + 4 * c + d)

/-- Consecutive unpadded coefficients give the controls three cells later. -/
private theorem positive_controls_eq (j : ℕ) :
    positiveControls (refinedSplineConvCoeff j) (refinedSplineConvCoeff (j + 1))
        (refinedSplineConvCoeff (j + 2)) (refinedSplineConvCoeff (j + 3)) =
      refinedSplineControls (j + 3) := by
  rw [refined_spline_controls_eq]
  have h (k : ℕ) :
      (if k + 3 < 3 then 0 else refinedSplineConvCoeff (k + 3 - 3)) =
        refinedSplineConvCoeff k := by
    simp only [ite_eq_right (not_lt_of_ge (Nat.le_add_left 3 k)), Nat.add_sub_cancel]
  simp only [positiveControls, Nat.add_right_comm j 3 1, Nat.add_right_comm j 3 2, h]

/-- Add the two integer numerators while reading each next coefficient once. -/
private def positiveBudgetFold (a b c : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0, 0)
  | d :: ds =>
    let tail := positiveBudgetFold b c d ds
    (|a - 2 * b + c| + |b - 2 * c + d| + tail.1,
      refinedPosMassNumerator (positiveControls a b c d) + tail.2)

/-- The curvature projection is the existing single-output evaluator. -/
private theorem positive_budget_curv (a b c : ℤ) (xs : List ℤ) :
    (positiveBudgetFold a b c xs).1 = refinedCurvatureFromList a b c xs := by
  induction xs generalizing a b c with
  | nil => rfl
  | cons d ds ih => simp only [positiveBudgetFold, refinedCurvatureFromList, ih]

/-- The mass projection sums the numerators built from the same coefficients. -/
private theorem positive_budget_mass (f : ℕ → ℤ) (n : ℕ) :
    (positiveBudgetFold (f 0) (f 1) (f 2)
      (List.ofFn fun i : Fin n ↦ f (i.val + 3))).2 =
      ∑ k ∈ Finset.range n,
        refinedPosMassNumerator (positiveControls (f k) (f (k + 1)) (f (k + 2)) (f (k + 3))) := by
  induction n generalizing f with
  | zero => rw [List.ofFn_zero, positiveBudgetFold, Finset.sum_range_zero]
  | succ n ih =>
    rw [List.ofFn_succ, positiveBudgetFold, Finset.sum_range_succ']
    simp only [Fin.val_zero, Fin.val_succ]
    have h := ih (fun i ↦ f (i + 1))
    simp only [Nat.reduceAdd] at h
    simp only [Nat.add_right_comm _ 1 3] at ⊢ h
    rw [h]
    simp only [Nat.add_right_comm _ 2 1, add_comm]

public section

/-- Restore one local convolution window and sum both the positive curvature
and absolute mass numerators for the cells starting at `origin + 3`. -/
def refinedPosBudgetStream (origin count bits lowBits highBits : ℕ)
    (lowSeed highSeed : ℤ) : ℤ × ℤ :=
  match refinedStreamCoefficients (count + 3) origin bits lowBits highBits lowSeed highSeed with
  | a :: b :: c :: tail => positiveBudgetFold a b c tail
  | _ => (0, 0)

/-- Certified digit windows give the two exact numerators for the same cells. -/
theorem refined_pos_budget_stream_eq {origin count bits lowBits highBits : ℕ}
    {lowSeed highSeed : ℤ}
    (hSquare : refinedDigitWindow (refinedBinaryInput ^ 2) origin (count + 3) = bits)
    (hLow : refinedDigitWindow refinedBinaryInput (origin - 289278) (count + 3) = lowBits)
    (hHigh : refinedDigitWindow refinedBinaryInput (min origin 289278 + 1) (count + 3) = highBits)
    (hLowSeed : refinedPrefixFromWord refinedBinaryInput (origin - 289278) = lowSeed)
    (hHighSeed : refinedPrefixFromWord refinedBinaryInput (min origin 289278 + 1) = highSeed) :
    refinedPosBudgetStream origin count bits lowBits highBits lowSeed highSeed =
      (∑ k ∈ Finset.range count, refinedPosCostInt (origin + k + 3),
        ∑ k ∈ Finset.range count,
          refinedPosMassNumerator (refinedSplineControls (origin + k + 3))) := by
  let f := refinedSignedWindowCoeff origin bits lowBits highBits lowSeed highSeed
  have hf (i : ℕ) (hi : i < count + 3) : f i = refinedSplineConvCoeff (origin + i) :=
    refined_signed_window_coeff_eq hSquare hLow hHigh hLowSeed hHighSeed hi
  unfold refinedPosBudgetStream
  rw [refined_stream_coefficients_eq, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
  change positiveBudgetFold (f 0) (f 1) (f 2) (List.ofFn fun i : Fin count ↦ f (i.val + 3)) = _
  apply Prod.ext
  · rw [positive_budget_curv]
    exact (refined_curvature_from_signed_list hf).symm
  · rw [positive_budget_mass]
    apply Finset.sum_congr rfl
    intro k hk
    have hb : k + 3 < count + 3 := Nat.add_lt_add_right (Finset.mem_range.mp hk) 3
    have h' (d : ℕ) (hd : d ≤ 3) : f (k + d) = refinedSplineConvCoeff (origin + k + d) := by
      rw [hf _ ((Nat.add_le_add_left hd k).trans_lt hb), Nat.add_assoc]
    have h0 : f k = refinedSplineConvCoeff (origin + k) := by
      simpa only [Nat.add_zero] using h' 0 (by decide)
    rw [h0, h' 1 (by decide), h' 2 (by decide), h' 3 (by decide), positive_controls_eq]


/-- Extract the five inputs of the joint accumulator from the packed samples
and their square, retaining just the block's needed digits and prefix sums. -/
def refinedPosBudgetWindow (word square origin count : ℕ) : ℤ × ℤ :=
  refinedPosBudgetStream origin count
    (refinedDigitWindow square origin (count + 3))
    (refinedDigitWindow word (origin - 289278) (count + 3))
    (refinedDigitWindow word (min origin 289278 + 1) (count + 3))
    (refinedPrefixFromWord word (origin - 289278))
    (refinedPrefixFromWord word (min origin 289278 + 1))

/-- The two positive budget numerators follow from a certified packed input and square. -/
theorem refined_pos_budget_window_eq {word square : ℕ} (origin count : ℕ)
    (hword : refinedBinaryInput = word) (hsquare : word ^ 2 = square) :
    refinedPosBudgetWindow word square origin count =
      (∑ k ∈ Finset.range count, refinedPosCostInt (origin + k + 3),
        ∑ k ∈ Finset.range count,
          refinedPosMassNumerator (refinedSplineControls (origin + k + 3))) := by
  subst word
  subst square
  exact refined_pos_budget_stream_eq rfl rfl rfl rfl rfl

/-- A certified residue suffices for windows contained in the known sample prefix. -/
theorem refined_pos_budget_of_residue {word origin count n : ℕ}
    (hword : refinedBinaryInput % (2 ^ 128) ^ n = word)
    (hSquare : origin + (count + 3) ≤ n)
    (hLow : origin - 289278 + (count + 3) ≤ n)
    (hHigh : min origin 289278 + 1 + (count + 3) ≤ n) :
    refinedPosBudgetWindow word (word ^ 2) origin count =
      (∑ k ∈ Finset.range count, refinedPosCostInt (origin + k + 3),
        ∑ k ∈ Finset.range count,
          refinedPosMassNumerator (refinedSplineControls (origin + k + 3))) :=
  refined_pos_budget_stream_eq (refined_square_window_of_residue hword hSquare)
    (refined_digit_window_of_residue hword hLow)
    (refined_digit_window_of_residue hword hHigh)
    (refined_prefix_of_residue hword ((Nat.le_add_right _ _).trans hLow))
    (refined_prefix_of_residue hword ((Nat.le_add_right _ _).trans hHigh))

/-- Curvature and mass numerators for consecutive positive cells. -/
def refinedPosBudgetSums (start count : ℕ) : ℤ × ℤ :=
  (∑ k ∈ Finset.range count, refinedPosCostInt (start + k),
    ∑ k ∈ Finset.range count, refinedPosMassNumerator (refinedSplineControls (start + k)))

/-- A checked convolution block computes both positive numerators. -/
theorem refined_pos_budget_of_square {word square j n : ℕ} {v : ℤ × ℤ}
    (hword : refinedBinaryInput = word) (hsquare : word ^ 2 = square)
    (hBlock : refinedPosBudgetWindow word square j n = v) :
    refinedPosBudgetSums (j + 3) n = v := by
  unfold refinedPosBudgetSums
  have h (k : ℕ) : j + 3 + k = j + k + 3 := Nat.add_right_comm _ _ _
  simpa only [h] using (refined_pos_budget_window_eq j n hword hsquare).symm.trans hBlock

/-- Consecutive positive windows join by adding their two numerators. -/
theorem refined_pos_budget_join {start m n : ℕ} {u v : ℤ × ℤ}
    (hLeft : refinedPosBudgetSums start m = u)
    (hRight : refinedPosBudgetSums (start + m) n = v) :
    refinedPosBudgetSums start (m + n) = (u.1 + v.1, u.2 + v.2) := by
  have h (j : ℕ) : start + (m + j) = start + m + j := (Nat.add_assoc _ _ _).symm
  simp only [refinedPosBudgetSums, Finset.sum_range_add, h]
  exact congrArg₂ Prod.mk
    (congrArg₂ (· + ·) (congrArg Prod.fst hLeft) (congrArg Prod.fst hRight))
    (congrArg₂ (· + ·) (congrArg Prod.snd hLeft) (congrArg Prod.snd hRight))

end

end PseudoPrime.PrimeTestBounds.MillerRabin
