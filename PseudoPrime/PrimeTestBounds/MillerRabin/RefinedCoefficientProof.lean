/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCoefficientReads
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGuardedBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveSigns
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPolynomial
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedControlLookup
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCurvatureWindow

/-! # Correctness of signed coefficient lists -/

-- The consumer-facing statements use scalar costs and interval endpoints.
set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The guarded digit gives the true coefficient throughout the padded degree.
Past the last guard the square polynomial has zero coefficient. -/
private theorem read_coefficient_eq (j : ℕ) :
    (if j < 578560 then
        (refinedBinaryDigit (centered + 2 ^ 127 * laneRepunit 578560) j : ℤ) - 2 ^ 127
      else 0) =
      refinedSplineConvCoeff j := by
  by_cases hj : j < 578560
  · rw [ite_eq_left hj]
    symm
    apply positive_digit_value hj
    rw [← coefficient_window_eq, refinedDigitWindow, pow_one, refinedBinaryDigit,
      add_comm ((2 : ℤ) ^ 127) (_ - _), sub_add_cancel]
  · rw [ite_eq_right hj, ← refined_sample_poly_square_coeff]
    exact
      (Polynomial.coeff_eq_zero_of_natDegree_lt
          (refined_sample_square_degree.trans_lt
            ((by decide : 578556 < 578560).trans_le (Nat.le_of_not_lt hj)))).symm

/-- Both the clipping score and the cost of a subdivided parent use this local
list of actual signed coefficients. The degree bound covers arbitrary requests. -/
private theorem coefficient_list_eq (start len : ℕ) :
    coefficientList start len =
      List.ofFn fun i : Fin len ↦ refinedSplineConvCoeff (start + i.val) := by
  exact coefficient_groups_eq _ (coefficient_group_eq _ read_coefficient_eq) _ _ _

/-- Convert the short signed read to the local array used by the Bernstein controls. -/
private noncomputable def checkedCoeffTable (start len : ℕ) : Array ℤ :=
  (coefficientList start len).toArray

/-- Both coefficient tables contain the same signed entries. The symbolic
square and the prefix seeds stay on the specification side of the equality. -/
private theorem checked_coeff_table_eq (start len : ℕ) :
    refinedCoeffWindow refinedBinaryInput (refinedBinaryInput ^ 2) start len =
      checkedCoeffTable start len := by
  unfold checkedCoeffTable refinedCoeffWindow refinedCoeffWindowFromDigits
  rw [coefficient_list_eq, refined_stream_coefficients_eq]
  apply congrArg List.toArray
  apply congrArg List.ofFn
  funext i
  exact refined_signed_window_coeff_eq rfl rfl rfl rfl rfl i.isLt

/-- Read the four signed coefficients starting three positions before j.
Both gain estimates and the boundary cell use this same local evaluation. -/
private noncomputable def checkedControls (j : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  refinedLocalControls (checkedCoeffTable (j - 3) 4) (j - 3) j

/-- For every cell, the four coefficients recover the exact controls.
Apply the local window theorem with no additional cells, including at the left edge. -/
private theorem checked_controls_eq (j : ℕ) : checkedControls j = refinedSplineControls j := by
  rw [checkedControls, ← checked_coeff_table_eq]
  exact refined_local_controls_eq (start := j) (count := 0) le_rfl le_rfl rfl rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
