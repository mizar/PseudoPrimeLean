/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.PaperStatements.MellinKernelBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuity and local integrability of inverse Mellin kernels

The inverse transform is continuous on the positive axis by dominated convergence.
Its real part divided by the square root is integrable up to zero, using the kernel mass.
These properties supply the weight for the truncated principal-character comparison.
-/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements.MellinKernel

/-- Every admissible kernel has a continuous inverse Mellin transform on positive
arguments. On the imaginary line, the Mellin power has norm one; the integrable kernel
therefore dominates the parameter-dependent integral. This supports cutoff approximation. -/
theorem continuousOn_transform (K : MellinKernel) : ContinuousOn K.transform (Set.Ioi 0) := by
  have hc : (-1 / 2 : ℝ) < 0 := by norm_num only
  have hc' : (0 : ℝ) ≤ 1 / 2 + K.delta := by linarith only [K.delta_pos]
  have hi := integrable_line K hc hc'
  have hcont :
    ContinuousOn
      (fun u : ℝ ↦
        ∫ t : ℝ, K.function ((0 : ℂ) + Complex.I * t) * (u : ℂ) ^ (-((0 : ℂ) + Complex.I * t)))
      (Set.Ioi 0) := by
    apply
      MeasureTheory.continuousOn_of_dominated (bound := fun t : ℝ ↦
        ‖K.function ((0 : ℂ) + Complex.I * t)‖)
    · intro u hu
      exact (K.mellin_integrable 0 u hc hc' hu).aestronglyMeasurable
    · intro u hu
      apply MeasureTheory.ae_of_all
      intro t
      have hp := norm_mellin_power (c := 0) (t := t) hu
      simp only [Complex.ofReal_zero, neg_zero, Real.rpow_zero] at hp
      rw [norm_mul, hp, mul_one]
    · exact hi.norm
    · apply MeasureTheory.ae_of_all
      intro t u hu
      exact
        (continuousAt_const.mul
            (Complex.continuousAt_ofReal_cpow_const u (-((0 : ℂ) + Complex.I * t))
              (Or.inr (ne_of_gt hu)))).continuousWithinAt
  exact continuousOn_const.mul hcont

end PseudoPrime.LLS.PaperStatements.MellinKernel
