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

/-! # Checked Appendix B unit intervals 43 through 72 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

section

-- Each check unfolds dot products of 241 frequencies. Longer roots are split into chunks.
set_option maxRecDepth 4096

private theorem root_43_checked : refinedDualRootCheck 43 = true := by decide +kernel

private theorem root_44_checked : refinedDualRootCheck 44 = true := by decide +kernel

private theorem root_45_checked : refinedDualRootCheck 45 = true := by decide +kernel

private theorem root_46_checked : refinedDualRootCheck 46 = true := by decide +kernel

private theorem root_47_checked : refinedDualRootCheck 47 = true := by decide +kernel

private theorem root_48_checked : refinedDualRootCheck 48 = true := by decide +kernel

private theorem root_49_checked : refinedDualRootCheck 49 = true := by decide +kernel

private theorem root_50_checked : refinedDualRootCheck 50 = true := by decide +kernel

private theorem root_51_checked : refinedDualRootCheck 51 = true := by decide +kernel

private theorem root_52_checked : refinedDualRootCheck 52 = true := by decide +kernel

private theorem root_53_checked : refinedDualRootCheck 53 = true := by decide +kernel

private theorem root_54_checked : refinedDualRootCheck 54 = true := by decide +kernel

private theorem root_55_checked : refinedDualRootCheck 55 = true := by decide +kernel

private theorem root_56_checked : refinedDualRootCheck 56 = true := by decide +kernel

private theorem root_57_checked : refinedDualRootCheck 57 = true := by decide +kernel

private theorem root_58_checked : refinedDualRootCheck 58 = true := by decide +kernel

private theorem root_59_checked : refinedDualRootCheck 59 = true := by decide +kernel

private theorem root_60_checked : refinedDualRootCheck 60 = true := by decide +kernel

private theorem root_61_checked : refinedDualRootCheck 61 = true := by decide +kernel

private theorem root_62_checked : refinedDualRootCheck 62 = true := by decide +kernel

private theorem root_63_checked : refinedDualRootCheck 63 = true := by decide +kernel

private theorem root_64_checked : refinedDualRootCheck 64 = true := by decide +kernel

private theorem root_65_checked : refinedDualRootCheck 65 = true := by decide +kernel

private theorem root_66_checked : refinedDualRootCheck 66 = true := by decide +kernel

private theorem root_67_checked : refinedDualRootCheck 67 = true := by decide +kernel

private theorem root_68_checked : refinedDualRootCheck 68 = true := by decide +kernel

private theorem root_69_checked : refinedDualRootCheck 69 = true := by decide +kernel

private theorem root_70_checked : refinedDualRootCheck 70 = true := by decide +kernel

private theorem root_71_checked : refinedDualRootCheck 71 = true := by decide +kernel

private theorem root_72_checked : refinedDualRootCheck 72 = true := by decide +kernel

end

private theorem checked_at (j : Fin 30) :
    refinedDualRootCheck
        ⟨43 + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 43) (by decide)⟩ =
      true := by
  fin_cases j
  · exact root_43_checked
  · exact root_44_checked
  · exact root_45_checked
  · exact root_46_checked
  · exact root_47_checked
  · exact root_48_checked
  · exact root_49_checked
  · exact root_50_checked
  · exact root_51_checked
  · exact root_52_checked
  · exact root_53_checked
  · exact root_54_checked
  · exact root_55_checked
  · exact root_56_checked
  · exact root_57_checked
  · exact root_58_checked
  · exact root_59_checked
  · exact root_60_checked
  · exact root_61_checked
  · exact root_62_checked
  · exact root_63_checked
  · exact root_64_checked
  · exact root_65_checked
  · exact root_66_checked
  · exact root_67_checked
  · exact root_68_checked
  · exact root_69_checked
  · exact root_70_checked
  · exact root_71_checked
  · exact root_72_checked

/-- Every root in the half-open index interval `[43, 73)` passes the
phase and Bernstein checks with the shared coefficient certificate. -/
theorem refined_dual_roots_043 (i : Fin 105) (hlo : 43 ≤ i.val) (hhi : i.val < 73) :
    refinedDualRootCheck i = true := by
  let j : Fin 30 := ⟨i.val - 43, Nat.sub_lt_sub_right hlo hhi⟩
  have he :
    (⟨43 + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 43) (by decide)⟩ : Fin 105) = i :=
    Fin.ext (Nat.add_sub_of_le hlo)
  exact he ▸ checked_at j

end PseudoPrime.PrimeTestBounds.MillerRabin
