/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100FastArithmetic
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100PrecisePhaseCheck

/-! # Exact finite check for low-zero endpoint 29 upper -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- The rational Taylor and finite-sum checks require a deeper reduction stack.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
-- The kernel checks the signed finite approximation at this endpoint.
/-- At endpoint 29 upper, the rational phase check succeeds and the
Horner-based finite approximation has the stated strict signed margin. -/
theorem endpoint_29_upper_check :
    endpointPrecisePhaseCheck ((101203 / 1024 : ℚ) + 1 / 100) = true ∧
      (913 / 10000000 : ℚ) < (endpointFastRotated ((101203 / 1024 : ℚ) + 1 / 100)).1 := by
  refine ⟨endpoint_precise_phase_uniform (by norm_num only) (by norm_num only), ?_⟩
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
