/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.MiddlePrefix
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpBatch1423

/-! # Joint prefix verification from 1423 through 2656 -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Starting with the valid prefix through 1422, replay the first sharp batch.
Weaken the psi coefficient to 4/5 while retaining the exact cursor at 2657. -/
theorem theta_entry :
    Valid ⟨2657, 2624016843000490, 2624050214203841, 64765146252886, 64765146253001⟩ ∧
      ∀ x : ℝ, 1423 ≤ x → x < 2657 → |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x := by
  obtain ⟨ht, h⟩ := sharpBatch1423 middle_prefix.1
  refine ⟨ht, fun x hl hr ↦ ?_⟩
  exact (h x hl hr).1.trans
    (mul_le_mul_of_nonneg_right (by norm_num only) (Real.sqrt_nonneg x))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
