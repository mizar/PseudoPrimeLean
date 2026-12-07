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

/-! # Checked Appendix B unit intervals 0 through 2 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

section

-- Each check unfolds dot products of 241 frequencies. Longer roots are split into chunks.
set_option maxRecDepth 4096

private theorem root_0_chunk_0 : refinedDualRootChunk 0 0 32 = true := by
  decide +kernel

private theorem root_0_chunk_32 : refinedDualRootChunk 0 32 32 = true := by
  decide +kernel

private theorem root_0_chunk_64 : refinedDualRootChunk 0 64 32 = true := by
  decide +kernel

private theorem root_0_tail : refinedDualRootTail 0 96 = true := by
  decide +kernel

private theorem root_0_checked : refinedDualRootCheck 0 = true :=
  refined_dual_root_tail_join root_0_chunk_0 (
    refined_dual_root_tail_join root_0_chunk_32 (
      refined_dual_root_tail_join root_0_chunk_64 (
        root_0_tail)))

private theorem root_1_chunk_0 : refinedDualRootChunk 1 0 32 = true := by
  decide +kernel

private theorem root_1_chunk_32 : refinedDualRootChunk 1 32 32 = true := by
  decide +kernel

private theorem root_1_chunk_64 : refinedDualRootChunk 1 64 32 = true := by
  decide +kernel

private theorem root_1_tail : refinedDualRootTail 1 96 = true := by
  decide +kernel

private theorem root_1_checked : refinedDualRootCheck 1 = true :=
  refined_dual_root_tail_join root_1_chunk_0 (
    refined_dual_root_tail_join root_1_chunk_32 (
      refined_dual_root_tail_join root_1_chunk_64 (
        root_1_tail)))

private theorem root_2_chunk_0 : refinedDualRootChunk 2 0 32 = true := by
  decide +kernel

private theorem root_2_chunk_32 : refinedDualRootChunk 2 32 32 = true := by
  decide +kernel

private theorem root_2_chunk_64 : refinedDualRootChunk 2 64 32 = true := by
  decide +kernel

private theorem root_2_tail : refinedDualRootTail 2 96 = true := by
  decide +kernel

private theorem root_2_checked : refinedDualRootCheck 2 = true :=
  refined_dual_root_tail_join root_2_chunk_0 (
    refined_dual_root_tail_join root_2_chunk_32 (
      refined_dual_root_tail_join root_2_chunk_64 (
        root_2_tail)))


end

private theorem checked_at (j : Fin 3) :
    refinedDualRootCheck ⟨0 + j.val, Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left j.isLt 0) (by decide)⟩ = true := by
  fin_cases j
  · exact root_0_checked
  · exact root_1_checked
  · exact root_2_checked

/-- Every root in the half-open index interval `[0, 3)` passes the
phase and Bernstein checks with the shared coefficient certificate. -/
theorem refined_dual_roots_000 (i : Fin 105) (hlo : 0 ≤ i.val) (hhi : i.val < 3) :
    refinedDualRootCheck i = true := by
  let j : Fin 3 := ⟨i.val - 0, Nat.sub_lt_sub_right hlo hhi⟩
  have he : (⟨0 + j.val, Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left j.isLt 0) (by decide)⟩ : Fin 105) = i :=
    Fin.ext (Nat.add_sub_of_le hlo)
  exact he ▸ checked_at j

end PseudoPrime.PrimeTestBounds.MillerRabin
