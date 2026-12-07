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

/-! # Checked Appendix B unit intervals 3 through 14 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

section

-- Each check unfolds dot products of 241 frequencies. Longer roots are split into chunks.
set_option maxRecDepth 4096

private theorem root_3_chunk_0 : refinedDualRootChunk 3 0 32 = true := by
  decide +kernel

private theorem root_3_chunk_32 : refinedDualRootChunk 3 32 32 = true := by
  decide +kernel

private theorem root_3_tail : refinedDualRootTail 3 64 = true := by
  decide +kernel

private theorem root_3_checked : refinedDualRootCheck 3 = true :=
  refined_dual_root_tail_join root_3_chunk_0 (
    refined_dual_root_tail_join root_3_chunk_32 (
      root_3_tail))

private theorem root_4_chunk_0 : refinedDualRootChunk 4 0 32 = true := by
  decide +kernel

private theorem root_4_tail : refinedDualRootTail 4 32 = true := by
  decide +kernel

private theorem root_4_checked : refinedDualRootCheck 4 = true :=
  refined_dual_root_tail_join root_4_chunk_0 (
    root_4_tail)

private theorem root_5_checked : refinedDualRootCheck 5 = true := by decide +kernel
private theorem root_6_checked : refinedDualRootCheck 6 = true := by decide +kernel
private theorem root_7_checked : refinedDualRootCheck 7 = true := by decide +kernel
private theorem root_8_checked : refinedDualRootCheck 8 = true := by decide +kernel
private theorem root_9_checked : refinedDualRootCheck 9 = true := by decide +kernel
private theorem root_10_checked : refinedDualRootCheck 10 = true := by decide +kernel
private theorem root_11_checked : refinedDualRootCheck 11 = true := by decide +kernel
private theorem root_12_checked : refinedDualRootCheck 12 = true := by decide +kernel
private theorem root_13_checked : refinedDualRootCheck 13 = true := by decide +kernel
private theorem root_14_checked : refinedDualRootCheck 14 = true := by decide +kernel

end

private theorem checked_at (j : Fin 12) :
    refinedDualRootCheck ⟨3 + j.val, Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left j.isLt 3) (by decide)⟩ = true := by
  fin_cases j
  · exact root_3_checked
  · exact root_4_checked
  · exact root_5_checked
  · exact root_6_checked
  · exact root_7_checked
  · exact root_8_checked
  · exact root_9_checked
  · exact root_10_checked
  · exact root_11_checked
  · exact root_12_checked
  · exact root_13_checked
  · exact root_14_checked

/-- Every root in the half-open index interval `[3, 15)` passes the
phase and Bernstein checks with the shared coefficient certificate. -/
theorem refined_dual_roots_003 (i : Fin 105) (hlo : 3 ≤ i.val) (hhi : i.val < 15) :
    refinedDualRootCheck i = true := by
  let j : Fin 12 := ⟨i.val - 3, Nat.sub_lt_sub_right hlo hhi⟩
  have he : (⟨3 + j.val, Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left j.isLt 3) (by decide)⟩ : Fin 105) = i :=
    Fin.ext (Nat.add_sub_of_le hlo)
  exact he ▸ checked_at j

end PseudoPrime.PrimeTestBounds.MillerRabin
