/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Overlap of the two sine grids -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 133. -/
theorem upper_batch_133 : upperBatch 133 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 134. -/
theorem upper_batch_134 : upperBatch 134 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
