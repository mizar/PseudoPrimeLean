/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat1536Tests
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat5488Tests
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFlat5500

/-! # Endpoint certificates for all 5500 centers -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- All 5500 centers have a zero within radius one millionth. Append the 3952
certified pairs after the prefix, followed by the last twelve pairs. -/
theorem short_all_certified : CertifiedCenters 5500 := by
  have h := short_batch_extend flat_1537_to_5488 short_prefix_1536
  exact short_batch_extend flat_through_5500 h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
