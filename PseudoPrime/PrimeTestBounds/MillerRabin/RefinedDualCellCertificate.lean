/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualRoundedInputs
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualRoundedInputs
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualData
import all PseudoPrime.Analysis.DyadicIntervalCover
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Certificates for the dyadic roots in the Appendix B band -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the phase and the rational lower comparison on every leaf in
one unit interval. All roots share the checked derivative coefficients
and the moment bound. Each phase is computed from its own leaf. -/
def refinedDualRootCheck (i : Fin 105) : Bool :=
  ((refinedDualForest i).intervals i.val (i.val + 1)).all fun p ↦
    let v := refinedDualPhaseCandidate p
    refinedDualPhaseCheck p v &&
      refinedDualCellCheck refinedDualWorkingScale v refinedDualRoundedWeight
        56417512 (1 / 4000000) p

/-- A successful root check supplies the analytic Taylor margin on any
leaf of that root. The checked coefficient rows are reused unchanged. -/
theorem refined_dual_root_check_sound {i : Fin 105} {p : ℚ × ℚ}
    (h : refinedDualRootCheck i = true)
    (hp : p ∈ (refinedDualForest i).intervals i.val (i.val + 1)) :
    refinedDualTaylorCell (1 / 4000000 : ℝ) p := by
  have hall := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp h) p hp)
  have hcell := refined_dual_numeric_cell (refinedDualPhaseCandidate p) refinedDualRoundedWeight
    refined_dual_rounded_weights_checked refined_dual_rounded_moment_checked hall.1 hall.2
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcell

/-- Certification of all unit intervals suffices for the strict bound on
the original Fourier objective. This interface needs only one Boolean
result per unit interval. -/
theorem refined_dual_fourier_of_roots (hc : ∀ i : Fin 105, refinedDualRootCheck i = true) :
    ∃ B : ℝ, 0 ≤ B ∧ B < 320717 / 250000 ∧
      ∀ {F : ℝ → ℂ}, MeasureTheory.Integrable F →
        (∀ t : ℝ, (FourierTransform.fourier F t).im = 0) →
        MeasureTheory.Integrable (refinedFourierObjective F) →
        2 * Real.pi * (∫ t : ℝ, refinedFourierObjective F t) ≤ B * ∫ x : ℝ, ‖F x‖ := by
  apply refined_dual_fourier_of_cells (δ := (1 / 4000000 : ℝ)) (by norm_num only)
  exact fun i _ hp ↦ refined_dual_root_check_sound (hc i) hp

section

-- Each root check unfolds the 241-frequency dot products for its leaves.
set_option maxRecDepth 4096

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

private theorem refined_dual_tail_root (j : Fin 9) :
    refinedDualRootCheck ⟨96 + j.val, Nat.add_lt_add_left j.isLt 96⟩ = true := by
  fin_cases j
  · exact root_96_checked
  · exact root_97_checked
  · exact root_98_checked
  · exact root_99_checked
  · exact root_100_checked
  · exact root_101_checked
  · exact root_102_checked
  · exact root_103_checked
  · exact root_104_checked

/-- All leaves in the nine unit intervals from 96 through 105 satisfy
the shared positive Taylor margin. -/
theorem refined_dual_tail_roots_checked (i : Fin 105) (hi : 96 ≤ i.val) :
    refinedDualRootCheck i = true := by
  let j : Fin 9 := ⟨i.val - 96, Nat.sub_lt_sub_right hi i.isLt⟩
  have he : (⟨96 + j.val, Nat.add_lt_add_left j.isLt 96⟩ : Fin 105) = i :=
    Fin.ext (Nat.add_sub_of_le hi)
  exact he ▸ refined_dual_tail_root j

end PseudoPrime.PrimeTestBounds.MillerRabin
