/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100PreciseLogArithmetic
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100PreciseLogUniform

/-! # Shared precise logarithm checks for the low-zero endpoints -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Every integer from 1 through 128 passes the precise rational logarithm check.
The uniform width bound applies directly throughout the interval. -/
theorem endpoint_precise_log_checks (n : ℕ) (hn : n ∈ Finset.Icc (1 : ℕ) 128) :
    endpointPreciseLogCheck n = true := by
  exact endpoint_precise_log_uniform (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
