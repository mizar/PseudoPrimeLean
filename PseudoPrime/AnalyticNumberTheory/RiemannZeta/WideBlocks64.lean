/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Reduced sine blocks 192 through 194 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and 160 columns in block 192. -/
theorem upper_batch_192 : upperBatch 192 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 193. -/
theorem upper_batch_193 : upperBatch 193 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 194. -/
theorem upper_batch_194 : upperBatch 194 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
