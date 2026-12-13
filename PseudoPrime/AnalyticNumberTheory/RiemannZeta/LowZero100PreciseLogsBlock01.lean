/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100PreciseLogArithmetic
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100PreciseLogUniform

/-! # Precise logarithm checks for the terms 17 through 32 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Every integer `17 ≤ n ≤ 32` passes the precise rational logarithm check.
This block is reused at all low-zero endpoints. -/
theorem endpoint_precise_log_block01 :
    ∀ n : Fin 16, endpointPreciseLogCheck (n.val + 17) = true := by
  intro n
  exact
    endpoint_precise_log_uniform ((by decide : 1 ≤ 17).trans (Nat.le_add_left 17 n.val))
      ((Nat.add_le_add_right (Nat.le_of_lt_succ n.isLt) 17).trans (by decide))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
