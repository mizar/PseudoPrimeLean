/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Reduced sine blocks 183 through 185 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and 160 columns in block 183. -/
theorem upper_batch_183 : upperBatch 183 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 184. -/
theorem upper_batch_184 : upperBatch 184 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 185. -/
theorem upper_batch_185 : upperBatch 185 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
