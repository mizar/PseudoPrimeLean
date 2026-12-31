/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCurvatureWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCurvatureWindow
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

end PseudoPrime.PrimeTestBounds.MillerRabin
