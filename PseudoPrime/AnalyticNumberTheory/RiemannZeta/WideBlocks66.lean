/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Reduced sine blocks 198 through 200 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and 160 columns in block 198. -/
theorem upper_batch_198 : upperBatch 198 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 199. -/
theorem upper_batch_199 : upperBatch 199 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 200. -/
theorem upper_batch_200 : upperBatch 200 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
