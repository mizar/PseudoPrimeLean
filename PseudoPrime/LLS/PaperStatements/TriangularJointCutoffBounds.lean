/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Joint scale and scale-one triangular cutoff -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- Differentiate a power times an affine logarithm at a positive input.
This identity supplies the three explicit primitives for the joint Abel estimate. -/
theorem jointPowerLog_deriv {t r a b : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z : ℝ ↦ z ^ r * (a + b * Real.log z))
      (t ^ (r - 1) * (r * (a + b * Real.log t) + b)) t := by
  have h :=
    (Real.hasDerivAt_rpow_const (p := r) (Or.inl ht.ne')).mul
      (((Real.hasDerivAt_log ht.ne').const_mul b).const_add a)
  have hp : t ^ r = t ^ (r - 1) * t := by
    have e := Real.rpow_add ht (r - 1) 1
    simp only [sub_add_cancel, Real.rpow_one] at e
    exact e
  have htinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have he : t ^ (r - 1) * t * (b * t⁻¹) = t ^ (r - 1) * b := by
    calc
      _ = t ^ (r - 1) * b * (t * t⁻¹) := by ring
      _ = _ := by rw [htinv, mul_one]
  apply h.congr_deriv
  rw [hp, he]
  ring

end PseudoPrime.LLS.PaperStatements
