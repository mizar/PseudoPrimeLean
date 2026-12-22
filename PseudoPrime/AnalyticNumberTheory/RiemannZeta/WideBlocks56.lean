/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Reduced sine blocks 168 through 170 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and 160 columns in block 168. -/
theorem upper_batch_168 : upperBatch 168 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 169. -/
theorem upper_batch_169 : upperBatch 169 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 170. -/
theorem upper_batch_170 : upperBatch 170 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
