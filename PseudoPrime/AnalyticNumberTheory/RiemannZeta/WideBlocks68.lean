/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Reduced sine blocks 204 through 206 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and 160 columns in block 204. -/
theorem upper_batch_204 : upperBatch 204 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 205. -/
theorem upper_batch_205 : upperBatch 205 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 206. -/
theorem upper_batch_206 : upperBatch 206 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
