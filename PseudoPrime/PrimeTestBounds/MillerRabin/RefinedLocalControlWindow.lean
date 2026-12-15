/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCurvatureWindow
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCurvatureWindow
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Recover Bernstein controls from a local coefficient range -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Restore local coefficients from the three digit windows and the two prefix seeds. -/
def refinedCoeffWindowFromDigits (start len bits lowBits highBits : ℕ) (lowSeed highSeed : ℤ) :
    Array ℤ :=
  (refinedStreamCoefficients len start bits lowBits highBits lowSeed highSeed).toArray

/-- Restore a contiguous coefficient range from a packed input and its square. -/
def refinedCoeffWindow (word square start len : ℕ) : Array ℤ :=
  refinedCoeffWindowFromDigits start len (refinedDigitWindow square start len)
    (refinedDigitWindow word (start - 289278) len)
    (refinedDigitWindow word (min start 289278 + 1) len)
    (refinedPrefixFromWord word (start - 289278))
    (refinedPrefixFromWord word (min start 289278 + 1))

/-- The coefficient window agrees with the actual convolution throughout its range. -/
theorem refined_coeff_window_get {word square start len i : ℕ} (hi : i < len)
    (hInput : refinedBinaryInput = word) (hSq : word ^ 2 = square) :
    (refinedCoeffWindow word square start len)[i]?.getD 0 = refinedSplineConvCoeff (start + i) := by
  have hSquare : refinedBinaryInput ^ 2 = square := by
    exact (congrArg (fun x : ℕ ↦ x ^ 2) hInput).trans hSq
  unfold refinedCoeffWindow refinedCoeffWindowFromDigits
  rw [refined_stream_coefficients_eq, List.getElem?_toArray,
    List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hi), List.getElem_ofFn,
    Option.getD_some]
  exact
    refined_signed_window_coeff_eq (congrArg (fun x ↦ refinedDigitWindow x start len) hSquare)
      (congrArg (fun x ↦ refinedDigitWindow x (start - 289278) len) hInput)
      (congrArg (fun x ↦ refinedDigitWindow x (min start 289278 + 1) len) hInput)
      (congrArg (fun x ↦ refinedPrefixFromWord x (start - 289278)) hInput)
      (congrArg (fun x ↦ refinedPrefixFromWord x (min start 289278 + 1)) hInput) hi

/-- Build cubic controls using only the coefficients in a local table and the left padding. -/
def refinedLocalControls (table : Array ℤ) (origin j : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let coeff (i : ℕ) := if i < 3 then 0 else table[i - 3 - origin]?.getD 0
  let u := coeff j
  let v := coeff (j + 1)
  let w := coeff (j + 2)
  let z := coeff (j + 3)
  (u + 4 * v + w, 4 * v + 2 * w, 2 * v + 4 * w, v + 4 * w + z)

/-- A window with three leading coefficients and one extra cell supplies the parent controls. -/
theorem refined_local_controls_eq {word square start count j : ℕ} (hj : start ≤ j)
    (hend : j ≤ start + count) (hInput : refinedBinaryInput = word) (hSq : word ^ 2 = square) :
    refinedLocalControls (refinedCoeffWindow word square (start - 3) (count + 4)) (start - 3) j =
      refinedSplineControls j := by
  have hRead (i : ℕ) (hLeft : j ≤ i) (hRight : i ≤ j + 3) :
    (if i < 3 then 0
      else (refinedCoeffWindow word square (start - 3) (count + 4))[i - 3 - (start - 3)]?.getD 0) =
      (if i < 3 then 0 else refinedSplineConvCoeff (i - 3)) := by
    by_cases hi : i < 3
    · rw [ite_eq_left hi, ite_eq_left hi]
    · have hIndex : i - 3 - (start - 3) ≤ count + 3 := by
        rw [Nat.sub_le_iff_le_add', Nat.sub_le_iff_le_add, Nat.add_right_comm, ← Nat.add_assoc]
        exact
          hRight.trans
            (Nat.add_le_add_right
              (hend.trans (Nat.add_le_add_right (Nat.sub_le_iff_le_add.mp le_rfl) count)) 3)
      rw [ite_eq_right hi, ite_eq_right hi,
        refined_coeff_window_get (Nat.lt_succ_of_le hIndex) hInput hSq,
        Nat.add_sub_of_le (Nat.sub_le_sub_right (hj.trans hLeft) 3)]
  rw [refined_spline_controls_eq]
  unfold refinedLocalControls
  dsimp only
  have hStep (k : ℕ) (hk : k ≤ 3) := hRead (j + k) (Nat.le_add_right j k) (Nat.add_le_add_left hk j)
  rw [hRead j le_rfl (Nat.le_add_right j 3), hStep 1 (by decide), hStep 2 (by decide),
    hStep 3 le_rfl]

/-- Once the input and square agree with the packed spline, the local
coefficient window supplies the controls for a negative block and its final join. -/
theorem refined_neg_budget_of_window {word square : ℕ} (start count : ℕ)
    (hInput : refinedBinaryInput = word) (hSq : word ^ 2 = square) :
    let origin := start - 3
    let table := refinedCoeffWindow word square origin (count + 4)
    refinedNegBudgetSums start count =
      refinedNegDecode (refinedNegIntBlock start count (refinedLocalControls table origin)) := by
  exact
    refined_neg_budget_sums_eq start count _
      (fun _ hj hend ↦ refined_local_controls_eq hj hend hInput hSq)

/-- Verify that candidate windows and prefix seeds suffice to obtain the
negative integer cost of the block and its join to the next parent. -/
theorem refined_neg_budget_of_digits {word square : ℕ} (start count bits lowBits highBits : ℕ)
    (lowSeed highSeed : ℤ) (hInput : refinedBinaryInput = word) (hSq : word ^ 2 = square)
    (hSquare : refinedDigitWindow square (start - 3) (count + 4) = bits)
    (hLow : refinedDigitWindow word (start - 3 - 289278) (count + 4) = lowBits)
    (hHigh : refinedDigitWindow word (min (start - 3) 289278 + 1) (count + 4) = highBits)
    (hLowSeed : refinedPrefixFromWord word (start - 3 - 289278) = lowSeed)
    (hHighSeed : refinedPrefixFromWord word (min (start - 3) 289278 + 1) = highSeed) :
    refinedNegBudgetSums start count =
      refinedNegDecode
        (refinedNegIntBlock start count
          (refinedLocalControls
            (refinedCoeffWindowFromDigits (start - 3) (count + 4) bits lowBits highBits lowSeed
              highSeed)
            (start - 3))) := by
  have h := refined_neg_budget_of_window start count hInput hSq
  simpa only [refinedCoeffWindow, hSquare, hLow, hHigh, hLowSeed, hHighSeed] using h

/-- A certified input prefix suffices to compute a negative-side cost block
when all three digit windows end within the prefix. The checker also reads
its two signed prefix seeds from the same packed remainder. -/
theorem refined_neg_budget_of_residue {low n : ℕ} (start count : ℕ)
    (h : refinedBinaryInput % (2 ^ 128) ^ n = low) (hSquare : start - 3 + (count + 4) ≤ n)
    (hLow : start - 3 - 289278 + (count + 4) ≤ n)
    (hHigh : min (start - 3) 289278 + 1 + (count + 4) ≤ n) :
    refinedNegBudgetSums start count =
      refinedNegDecode
        (refinedNegIntBlock start count
          (refinedLocalControls (refinedCoeffWindow low (low ^ 2) (start - 3) (count + 4))
            (start - 3))) := by
  exact
    refined_neg_budget_of_digits start count _ _ _ _ _ rfl rfl
      (refined_square_window_of_residue h hSquare) (refined_digit_window_of_residue h hLow)
      (refined_digit_window_of_residue h hHigh)
      (refined_prefix_of_residue h ((Nat.le_add_right _ _).trans hLow))
      (refined_prefix_of_residue h ((Nat.le_add_right _ _).trans hHigh))

end PseudoPrime.PrimeTestBounds.MillerRabin
