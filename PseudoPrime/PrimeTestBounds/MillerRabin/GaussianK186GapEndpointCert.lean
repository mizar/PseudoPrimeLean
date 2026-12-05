/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186GroupedEndpoints
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186GroupedEndpoints
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186GapEval
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186GapExp
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186FiniteCells
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186GapEndpoint

/-! # Shared endpoint certificates for the twenty K186 cells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Certify the lower residual value at endpoint 4. -/
private theorem endpoint_4 :
    ((endpoints 4).2 : ℝ) ≤ k186FiniteGap (((endpoints 4).1 : ℝ) / 32) := by
  exact
    k186_gap_lower_of_compare _ (k186_gap_exp_lower_pos _) (k186_gap_exp_lower_pos _)
      (k186_gap_exp_lower_pos _) (by decide +kernel)

/-- Certify the lower residual value at endpoint 6. -/
private theorem endpoint_6 :
    ((endpoints 6).2 : ℝ) ≤ k186FiniteGap (((endpoints 6).1 : ℝ) / 32) := by
  exact
    k186_gap_lower_of_compare _ (k186_gap_exp_lower_pos _) (k186_gap_exp_lower_pos _)
      (k186_gap_exp_lower_pos _) (by decide +kernel)

/-- Certify the lower residual value at endpoint 10. -/
private theorem endpoint_10 :
    ((endpoints 10).2 : ℝ) ≤ k186FiniteGap (((endpoints 10).1 : ℝ) / 32) := by
  exact
    k186_gap_lower_of_compare _ (k186_gap_exp_lower_pos _) (k186_gap_exp_lower_pos _)
      (k186_gap_exp_lower_pos _) (by decide +kernel)

/-- The checked estimates, indexed by the distinct endpoints. -/
private theorem endpoint_lower (i : Fin 21) :
    ((endpoints i).2 : ℝ) ≤ k186FiniteGap (((endpoints i).1 : ℝ) / 32) := by
  fin_cases i
  · exact endpoint_0
  · exact endpoint_1
  · exact endpoint_2
  · exact endpoint_3
  · exact endpoint_4
  · exact endpoint_5
  · exact endpoint_6
  · exact endpoint_7
  · exact endpoint_8
  · exact endpoint_9
  · exact endpoint_10
  · exact endpoint_11
  · exact endpoint_12
  · exact endpoint_13
  · exact endpoint_14
  · exact endpoint_15
  · exact endpoint_16
  · exact endpoint_17
  · exact endpoint_18
  · exact endpoint_19
  · exact endpoint_20

/-- Each left endpoint uses the corresponding entry of the shared certificate. -/
theorem k186_gap_left_checked (i : Fin 20) :
    ((k186FiniteCell i).lowerLeft : ℝ) ≤ k186FiniteGap (k186FiniteCell i).left := by
  have he :
    (k186FiniteCell i).left = ((endpoints i.castSucc).1 : ℚ) / 32 ∧
      (k186FiniteCell i).lowerLeft = (endpoints i.castSucc).2 := by
    fin_cases i <;> decide +kernel
  rw [he.1, he.2, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
  exact endpoint_lower i.castSucc

/-- Each right endpoint uses the next entry of the shared certificate. -/
theorem k186_gap_right_checked (i : Fin 20) :
    ((k186FiniteCell i).lowerRight : ℝ) ≤ k186FiniteGap (k186FiniteCell i).right := by
  have he :
    (k186FiniteCell i).right = ((endpoints i.succ).1 : ℚ) / 32 ∧
      (k186FiniteCell i).lowerRight = (endpoints i.succ).2 := by
    fin_cases i <;> decide +kernel
  rw [he.1, he.2, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
  exact endpoint_lower i.succ

end PseudoPrime.PrimeTestBounds.MillerRabin
