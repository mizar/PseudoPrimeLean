/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100PreciseLogArithmetic
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100PreciseLogUniform

/-! # Precise logarithm checks for the terms 65 through 80 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Every integer `65 ≤ n ≤ 80` passes the precise rational logarithm check.
This block is reused at all low-zero endpoints. -/
theorem endpoint_precise_log_block04 :
    ∀ n : Fin 16, endpointPreciseLogCheck (n.val + 65) = true := by
  intro n
  exact
    endpoint_precise_log_uniform ((by decide : 1 ≤ 65).trans (Nat.le_add_left 65 n.val))
      ((Nat.add_le_add_right (Nat.le_of_lt_succ n.isLt) 65).trans (by decide))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
