/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Reduced sine blocks 141 through 143 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and 160 columns in block 141. -/
theorem upper_batch_141 : upperBatch 141 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 142. -/
theorem upper_batch_142 : upperBatch 142 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 143. -/
theorem upper_batch_143 : upperBatch 143 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
