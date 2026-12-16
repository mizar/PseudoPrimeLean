/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPhaseSum
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPhaseSum

/-! # Shared midpoint phase certificates for theta (ThetaSharedNodes09) -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- At grid index 22456, round the signed phase upper bound upward
to thousandths. Kernel evaluation certifies this shared endpoint. -/
public theorem sharedNode22456 :
    RiemannZeta.sincPhaseUpper (22456 / 1024 : ℚ) ≤ (453 / 1000 : ℚ) := by
  decide +kernel

/-- At grid index 22490, round the signed phase upper bound upward
to thousandths. Kernel evaluation certifies this shared endpoint. -/
public theorem sharedNode22490 :
    RiemannZeta.sincPhaseUpper (22490 / 1024 : ℚ) ≤ (335 / 1000 : ℚ) := by
  decide +kernel

/-- At grid index 22528, round the signed phase upper bound upward
to thousandths. Kernel evaluation certifies this shared endpoint. -/
public theorem sharedNode22528 :
    RiemannZeta.sincPhaseUpper (22528 / 1024 : ℚ) ≤ (-15 / 1000 : ℚ) := by
  decide +kernel

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
