/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrals of exponential absolute-value decay

Splitting at zero proves absolute integrability and the exact integral.
These formulas evaluate finite exponential majorants on the whole real line.
-/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For a positive rate the absolute-value exponential is integrable.
Split the real line into its two half-lines and apply exponential convergence.
This supplies integrable majorants for vertical gamma values. -/
theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable (fun t : ℝ ↦ Real.exp (-a * |t|)) := by
  have hl : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-a * |t|)) (Set.Iic 0) := by
    apply
      (MeasureTheory.integrableOn_congr_fun ?_ measurableSet_Iic).mpr
        (integrableOn_exp_mul_Iic ha 0)
    intro t ht
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp ht)]
    congr 1
    ring
  have hr : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-a * |t|)) (Set.Ioi 0) := by
    apply
      (MeasureTheory.integrableOn_congr_fun ?_ measurableSet_Ioi).mpr
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0)
    intro t ht
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]
  exact MeasureTheory.integrableOn_univ.mp ((Set.Iic_union_Ioi (a := (0 : ℝ))) ▸ hl.union hr)

end PseudoPrime.Analysis
