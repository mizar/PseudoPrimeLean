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

/-! # Checked Appendix B unit intervals 73 through 104 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

section

-- Each check unfolds dot products of 241 frequencies. Longer roots are split into chunks.
set_option maxRecDepth 4096

private theorem root_73_checked : refinedDualRootCheck 73 = true := by decide +kernel

private theorem root_74_checked : refinedDualRootCheck 74 = true := by decide +kernel

private theorem root_75_checked : refinedDualRootCheck 75 = true := by decide +kernel

private theorem root_76_checked : refinedDualRootCheck 76 = true := by decide +kernel

private theorem root_77_checked : refinedDualRootCheck 77 = true := by decide +kernel

private theorem root_78_checked : refinedDualRootCheck 78 = true := by decide +kernel

private theorem root_79_checked : refinedDualRootCheck 79 = true := by decide +kernel

private theorem root_80_checked : refinedDualRootCheck 80 = true := by decide +kernel

private theorem root_81_checked : refinedDualRootCheck 81 = true := by decide +kernel

private theorem root_82_checked : refinedDualRootCheck 82 = true := by decide +kernel

private theorem root_83_checked : refinedDualRootCheck 83 = true := by decide +kernel

private theorem root_84_checked : refinedDualRootCheck 84 = true := by decide +kernel

private theorem root_85_checked : refinedDualRootCheck 85 = true := by decide +kernel

private theorem root_86_checked : refinedDualRootCheck 86 = true := by decide +kernel

private theorem root_87_checked : refinedDualRootCheck 87 = true := by decide +kernel

private theorem root_88_checked : refinedDualRootCheck 88 = true := by decide +kernel

private theorem root_89_checked : refinedDualRootCheck 89 = true := by decide +kernel

private theorem root_90_checked : refinedDualRootCheck 90 = true := by decide +kernel

private theorem root_91_checked : refinedDualRootCheck 91 = true := by decide +kernel

private theorem root_92_checked : refinedDualRootCheck 92 = true := by decide +kernel

private theorem root_93_checked : refinedDualRootCheck 93 = true := by decide +kernel

private theorem root_94_checked : refinedDualRootCheck 94 = true := by decide +kernel

private theorem root_95_checked : refinedDualRootCheck 95 = true := by decide +kernel

private theorem root_96_checked : refinedDualRootCheck 96 = true := by decide +kernel

private theorem root_97_checked : refinedDualRootCheck 97 = true := by decide +kernel

private theorem root_98_checked : refinedDualRootCheck 98 = true := by decide +kernel

private theorem root_99_checked : refinedDualRootCheck 99 = true := by decide +kernel

private theorem root_100_checked : refinedDualRootCheck 100 = true := by decide +kernel

private theorem root_101_checked : refinedDualRootCheck 101 = true := by decide +kernel

private theorem root_102_checked : refinedDualRootCheck 102 = true := by decide +kernel

private theorem root_103_checked : refinedDualRootCheck 103 = true := by decide +kernel

private theorem root_104_checked : refinedDualRootCheck 104 = true := by decide +kernel

end

private theorem checked_at (j : Fin 32) :
    refinedDualRootCheck
        ⟨73 + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 73) (by decide)⟩ =
      true := by
  fin_cases j
  · exact root_73_checked
  · exact root_74_checked
  · exact root_75_checked
  · exact root_76_checked
  · exact root_77_checked
  · exact root_78_checked
  · exact root_79_checked
  · exact root_80_checked
  · exact root_81_checked
  · exact root_82_checked
  · exact root_83_checked
  · exact root_84_checked
  · exact root_85_checked
  · exact root_86_checked
  · exact root_87_checked
  · exact root_88_checked
  · exact root_89_checked
  · exact root_90_checked
  · exact root_91_checked
  · exact root_92_checked
  · exact root_93_checked
  · exact root_94_checked
  · exact root_95_checked
  · exact root_96_checked
  · exact root_97_checked
  · exact root_98_checked
  · exact root_99_checked
  · exact root_100_checked
  · exact root_101_checked
  · exact root_102_checked
  · exact root_103_checked
  · exact root_104_checked

/-- Every root in the half-open index interval `[73, 105)` passes the
phase and Bernstein checks with the shared coefficient certificate. -/
theorem refined_dual_roots_073 (i : Fin 105) (hlo : 73 ≤ i.val) (hhi : i.val < 105) :
    refinedDualRootCheck i = true := by
  let j : Fin 32 := ⟨i.val - 73, Nat.sub_lt_sub_right hlo hhi⟩
  have he :
    (⟨73 + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 73) (by decide)⟩ : Fin 105) = i :=
    Fin.ext (Nat.add_sub_of_le hlo)
  exact he ▸ checked_at j

end PseudoPrime.PrimeTestBounds.MillerRabin
