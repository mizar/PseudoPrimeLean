/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Reduced sine blocks 135 through 137 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and 160 columns in block 135. -/
theorem upper_batch_135 : upperBatch 135 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 136. -/
theorem upper_batch_136 : upperBatch 136 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 137. -/
theorem upper_batch_137 : upperBatch 137 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
