/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100CachedLogs
import PseudoPrime.Analysis.LogTaylorInteger

/-! # Cached logarithm identities for the terms 17 through 32 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For `17 ≤ n ≤ 32`, the cached rational logarithm equals the internally computed value.
The identities are used to avoid recomputing a logarithm at every endpoint. -/
theorem endpoint_cached_log_block01 :
    ∀ n : Fin 16, endpointCachedLog (n.val + 17) = endpointPreciseLog (n.val + 17) := by
  simp only [endpointPreciseLog, Analysis.rationalPreciseLogUpper,
    ← Analysis.rational_log_series_fast_eq]
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
