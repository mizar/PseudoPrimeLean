/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualRoundedInputs
import Mathlib.Tactic.NormNum

/-! # Certificates for the dyadic roots in the Appendix B band -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private def refinedDualLeafCheck (p : ℚ × ℚ) : Bool :=
  let v := refinedDualPhaseCandidate p
  refinedDualPhaseCheck p v &&
    refinedDualCellCheckWithTotals refinedDualWorkingScale v refinedDualRoundedWeight
      refinedDualWeightTotal 56417512 (1 / 4000000) p

private def refinedDualRootLeaves (i : Fin 105) : List (ℚ × ℚ) :=
  (refinedDualForest i).intervals i.val (i.val + 1)

/-- Check every leaf after the given number of leaves of a unit interval.
This suffix check allows large roots to be certified in smaller parts. -/
def refinedDualRootTail (i : Fin 105) (start : ℕ) : Bool :=
  ((refinedDualRootLeaves i).drop start).all refinedDualLeafCheck

/-- Check the indicated number of leaves starting at the given index. -/
def refinedDualRootChunk (i : Fin 105) (start count : ℕ) : Bool :=
  (((refinedDualRootLeaves i).drop start).take count).all refinedDualLeafCheck

/-- Check the phase and the rational lower comparison on every leaf in
one unit interval, using the shared rounded rows and their totals. -/
def refinedDualRootCheck (i : Fin 105) : Bool :=
  refinedDualRootTail i 0

/-- A checked chunk and the suffix immediately after it certify their
entire union. The list identity prevents gaps between the checked slices. -/
theorem refined_dual_root_tail_join {i : Fin 105} {start count : ℕ}
    (hc : refinedDualRootChunk i start count = true)
    (ht : refinedDualRootTail i (start + count) = true) : refinedDualRootTail i start = true := by
  let xs := (refinedDualRootLeaves i).drop start
  change (xs.take count).all refinedDualLeafCheck = true at hc
  change xs.all refinedDualLeafCheck = true
  have hs : (xs.drop count).all refinedDualLeafCheck = true := by
    simpa only [xs, List.drop_drop, refinedDualRootTail] using ht
  calc
    xs.all refinedDualLeafCheck = (xs.take count ++ xs.drop count).all refinedDualLeafCheck :=
      congrArg (fun ys ↦ ys.all refinedDualLeafCheck) (List.take_append_drop count xs).symm
    _ = true := by simp only [List.all_append, hc, hs, Bool.and_self]

/-- A successful root check supplies the analytic Taylor margin on any
leaf of that root. The checked coefficient rows are reused unchanged. -/
theorem refined_dual_root_check_sound {i : Fin 105} {p : ℚ × ℚ} (h : refinedDualRootCheck i = true)
    (hp : p ∈ (refinedDualForest i).intervals i.val (i.val + 1)) :
    refinedDualTaylorCell (1 / 4000000 : ℝ) p := by
  have hLeaves : (refinedDualRootLeaves i).all refinedDualLeafCheck = true := h
  have hall := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp hLeaves) p hp)
  have hcellCheck :=
    (refined_dual_cell_check_with_totals_eq refinedDualWorkingScale (refinedDualPhaseCandidate p)
          refinedDualRoundedWeight refinedDualWeightTotal 56417512 (1 / 4000000) p
          refined_dual_weight_total).symm ▸
      hall.2
  have hcell :=
    refined_dual_numeric_cell (refinedDualPhaseCandidate p) refinedDualRoundedWeight
      refined_dual_rounded_weights_checked refined_dual_rounded_moment_checked hall.1 hcellCheck
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcell

/-- Certification of all unit intervals suffices for the strict bound on
the original Fourier objective. This interface needs only one Boolean
result per unit interval. -/
theorem refined_dual_fourier_of_roots (hc : ∀ i : Fin 105, refinedDualRootCheck i = true) :
    ∃ B : ℝ,
      0 ≤ B ∧
        B < 320717 / 250000 ∧
        ∀ {F : ℝ → ℂ},
          MeasureTheory.Integrable F →
            (∀ t : ℝ, (FourierTransform.fourier F t).im = 0) →
            MeasureTheory.Integrable (refinedFourierObjective F) →
            2 * Real.pi * (∫ t : ℝ, refinedFourierObjective F t) ≤ B * ∫ x : ℝ, ‖F x‖ := by
  apply refined_dual_fourier_of_cells (δ := (1 / 4000000 : ℝ)) (by norm_num only)
  exact fun i _ hp ↦ refined_dual_root_check_sound (hc i) hp

end PseudoPrime.PrimeTestBounds.MillerRabin
