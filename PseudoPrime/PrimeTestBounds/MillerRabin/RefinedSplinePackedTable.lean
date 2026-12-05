/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineConvolution
import PseudoPrime.PrimeTestBounds.MillerRabin.PackedSplineDigits

/-! # A shared table of packed refined convolution digits -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Extract and store the digits of the shared square in one balanced
traversal. The table is private to the integer coefficient evaluator. -/
@[irreducible]
private def refinedPackedDigits : Array ℕ :=
  (unpackSplineDigits (2 ^ 200) 16 578557 refinedPackedSquare.val).toArray

/-- Each stored digit agrees with individual extraction from the
original packed square. -/
private theorem refined_packed_digit_eq {k : ℕ} (hk : k < 578557) :
    (refinedPackedDigits[k]?.getD 0) =
      (refinedPackedSquare.val >>> (200 * k)) &&& (2 ^ 200 - 1) := by
  unfold refinedPackedDigits
  rw [unpack_spline_digits_eq, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, pow_mul]

/-- Recover one signed convolution coefficient from a table lookup
and the same offset correction as the individual digit evaluator. -/
private def refinedTableCoeff (k : ℕ) : ℤ :=
  if k < 578557 then
    let l := k - 289278
    let h := min k 289278 + 1
    ((refinedPackedDigits[k]?.getD 0 : ℕ) : ℤ) -
      (2 * 10 ^ 27 * (refinedPrefixSum h - refinedPrefixSum l) + ((h - l : ℕ) : ℤ) * (10 ^ 27) ^ 2)
  else 0

/-- Table decoding preserves the packed integer coefficient. -/
private theorem refined_table_coeff_eq (k : ℕ) :
    refinedTableCoeff k = refinedSplinePackedCoeff k := by
  by_cases h : k < 578557
  · simp only [refinedTableCoeff, refinedSplinePackedCoeff, ite_eq_left h,
      refined_packed_digit_eq h]
  · simp only [refinedTableCoeff, refinedSplinePackedCoeff, ite_eq_right h]

/-- The four Bernstein controls of a cell, recovered from a shared
digit table with the same zero padding as the mathematical grid. -/
def refinedSplineTableControls (j : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let coeff (i : ℕ) := if i < 3 then 0 else refinedTableCoeff (i - 3)
  let u := coeff j
  let v := coeff (j + 1)
  let w := coeff (j + 2)
  let z := coeff (j + 3)
  (u + 4 * v + w, 4 * v + 2 * w, 2 * v + 4 * w, v + 4 * w + z)

/-- The table evaluator returns the exact Bernstein controls for every cell. -/
theorem refined_spline_table_controls_eq (j : ℕ) :
    refinedSplineTableControls j = refinedSplineControls j := by
  rw [← refined_spline_packed_controls_eq]
  simp only [refinedSplineTableControls, refinedSplinePackedControls, refined_table_coeff_eq]

end PseudoPrime.PrimeTestBounds.MillerRabin
