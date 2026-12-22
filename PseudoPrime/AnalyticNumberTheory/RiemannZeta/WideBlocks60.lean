/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Reduced sine blocks 180 through 182 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and 160 columns in block 180. -/
theorem upper_batch_180 : upperBatch 180 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 181. -/
theorem upper_batch_181 : upperBatch 181 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 182. -/
theorem upper_batch_182 : upperBatch 182 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
