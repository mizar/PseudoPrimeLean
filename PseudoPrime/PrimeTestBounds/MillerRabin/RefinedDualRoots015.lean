/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualCellCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualCellCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualRoundedInputs
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualData
import all PseudoPrime.Analysis.DyadicIntervalCover
import Mathlib.Tactic.FinCases

/-! # Checked Appendix B unit intervals 15 through 42 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

section

-- Each check unfolds dot products of 241 frequencies. Longer roots are split into chunks.
set_option maxRecDepth 4096

private theorem root_15_checked : refinedDualRootCheck 15 = true := by decide +kernel

private theorem root_16_checked : refinedDualRootCheck 16 = true := by decide +kernel

private theorem root_17_checked : refinedDualRootCheck 17 = true := by decide +kernel

private theorem root_18_checked : refinedDualRootCheck 18 = true := by decide +kernel

private theorem root_19_checked : refinedDualRootCheck 19 = true := by decide +kernel

private theorem root_20_checked : refinedDualRootCheck 20 = true := by decide +kernel

private theorem root_21_checked : refinedDualRootCheck 21 = true := by decide +kernel

private theorem root_22_checked : refinedDualRootCheck 22 = true := by decide +kernel

private theorem root_23_checked : refinedDualRootCheck 23 = true := by decide +kernel

private theorem root_24_checked : refinedDualRootCheck 24 = true := by decide +kernel

private theorem root_25_checked : refinedDualRootCheck 25 = true := by decide +kernel

private theorem root_26_checked : refinedDualRootCheck 26 = true := by decide +kernel

private theorem root_27_checked : refinedDualRootCheck 27 = true := by decide +kernel

private theorem root_28_checked : refinedDualRootCheck 28 = true := by decide +kernel

private theorem root_29_checked : refinedDualRootCheck 29 = true := by decide +kernel

private theorem root_30_checked : refinedDualRootCheck 30 = true := by decide +kernel

private theorem root_31_checked : refinedDualRootCheck 31 = true := by decide +kernel

private theorem root_32_checked : refinedDualRootCheck 32 = true := by decide +kernel

private theorem root_33_checked : refinedDualRootCheck 33 = true := by decide +kernel

private theorem root_34_checked : refinedDualRootCheck 34 = true := by decide +kernel

private theorem root_35_checked : refinedDualRootCheck 35 = true := by decide +kernel

private theorem root_36_checked : refinedDualRootCheck 36 = true := by decide +kernel

private theorem root_37_checked : refinedDualRootCheck 37 = true := by decide +kernel

private theorem root_38_checked : refinedDualRootCheck 38 = true := by decide +kernel

private theorem root_39_checked : refinedDualRootCheck 39 = true := by decide +kernel

private theorem root_40_checked : refinedDualRootCheck 40 = true := by decide +kernel

private theorem root_41_checked : refinedDualRootCheck 41 = true := by decide +kernel

private theorem root_42_checked : refinedDualRootCheck 42 = true := by decide +kernel

end

private theorem checked_at (j : Fin 28) :
    refinedDualRootCheck
        ⟨15 + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 15) (by decide)⟩ =
      true := by
  fin_cases j
  · exact root_15_checked
  · exact root_16_checked
  · exact root_17_checked
  · exact root_18_checked
  · exact root_19_checked
  · exact root_20_checked
  · exact root_21_checked
  · exact root_22_checked
  · exact root_23_checked
  · exact root_24_checked
  · exact root_25_checked
  · exact root_26_checked
  · exact root_27_checked
  · exact root_28_checked
  · exact root_29_checked
  · exact root_30_checked
  · exact root_31_checked
  · exact root_32_checked
  · exact root_33_checked
  · exact root_34_checked
  · exact root_35_checked
  · exact root_36_checked
  · exact root_37_checked
  · exact root_38_checked
  · exact root_39_checked
  · exact root_40_checked
  · exact root_41_checked
  · exact root_42_checked

/-- Every root in the half-open index interval `[15, 43)` passes the
phase and Bernstein checks with the shared coefficient certificate. -/
theorem refined_dual_roots_015 (i : Fin 105) (hlo : 15 ≤ i.val) (hhi : i.val < 43) :
    refinedDualRootCheck i = true := by
  let j : Fin 28 := ⟨i.val - 15, Nat.sub_lt_sub_right hlo hhi⟩
  have he :
    (⟨15 + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 15) (by decide)⟩ : Fin 105) = i :=
    Fin.ext (Nat.add_sub_of_le hlo)
  exact he ▸ checked_at j

end PseudoPrime.PrimeTestBounds.MillerRabin
