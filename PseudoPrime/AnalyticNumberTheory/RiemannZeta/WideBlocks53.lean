/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Reduced sine blocks 159 through 161 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and 160 columns in block 159. -/
theorem upper_batch_159 : upperBatch 159 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 160. -/
theorem upper_batch_160 : upperBatch 160 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 161. -/
theorem upper_batch_161 : upperBatch 161 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
