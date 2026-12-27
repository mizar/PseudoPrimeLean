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

/-! # Monotonicity tools for the refined residual envelope -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At positive `x`, differentiate a fifth power of an affine logarithm times a real power.
The product and chain rules give the displayed factorization, whose last factor controls
monotonicity of the logarithmic terms in the residual envelope. -/
theorem refined_log_fifth_deriv {b p x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (b + 2 * Real.log t) ^ 5 * t ^ (-p))
      (x ^ (-p - 1) * (b + 2 * Real.log x) ^ 4 * (10 - p * (b + 2 * Real.log x))) x := by
  have hd :=
    (((Real.hasDerivAt_log hx.ne').const_mul 2).const_add b).pow 5 |>.mul
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := -p))
  have he :
    5 * (b + 2 * Real.log x) ^ 4 * (2 * x⁻¹) * x ^ (-p) +
        (b + 2 * Real.log x) ^ 5 * (-p * x ^ (-p - 1)) =
      x ^ (-p - 1) * (b + 2 * Real.log x) ^ 4 * (10 - p * (b + 2 * Real.log x)) := by
    rw [Real.rpow_sub_one hx.ne' (-p)]
    ring
  exact he ▸ hd

/-- For `E ≥ 1` and `p ≥ 0`, the logarithmic fifth-power factor decreases on `[E, ∞)`
provided its derivative is nonpositive at `E`. Monotonicity of the logarithm preserves
that sign throughout the interval, allowing a residual term to be bounded at its entrance. -/
theorem refined_log_fifth_antitone {b p E : ℝ} (hE : 1 ≤ E) (hp : 0 ≤ p)
    (hbound : 10 ≤ p * (b + 2 * Real.log E)) :
    AntitoneOn (fun t : ℝ ↦ (b + 2 * Real.log t) ^ 5 * t ^ (-p)) (Set.Ici E) := by
  apply
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici E)
      (fun x hx ↦
        (refined_log_fifth_deriv (b := b) (p := p)
            (zero_lt_one.trans_le (hE.trans hx))).continuousAt.continuousWithinAt)
      (fun x hx ↦
        (refined_log_fifth_deriv (b := b) (p := p)
            (zero_lt_one.trans_le (hE.trans (interior_subset hx)))).hasDerivWithinAt)
  intro x hx
  have hxE : E ≤ x := interior_subset hx
  have hl := Real.log_le_log (zero_lt_one.trans_le hE) hxE
  have hm :=
    mul_le_mul_of_nonneg_left (show b + 2 * Real.log E ≤ b + 2 * Real.log x by linarith only [hl])
      hp
  have hs : 10 - p * (b + 2 * Real.log x) ≤ 0 := by linarith only [hbound, hm]
  exact
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hE.trans hxE)) _)
        (Even.pow_nonneg (by decide : Even 4) _))
      hs

end PseudoPrime.PrimeTestBounds.MillerRabin
