/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Reduced sine blocks 195 through 197 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and 160 columns in block 195. -/
theorem upper_batch_195 : upperBatch 195 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 196. -/
theorem upper_batch_196 : upperBatch 196 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 197. -/
theorem upper_batch_197 : upperBatch 197 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
