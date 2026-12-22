/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Reduced sine blocks 165 through 167 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and 160 columns in block 165. -/
theorem upper_batch_165 : upperBatch 165 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 166. -/
theorem upper_batch_166 : upperBatch 166 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 167. -/
theorem upper_batch_167 : upperBatch 167 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
