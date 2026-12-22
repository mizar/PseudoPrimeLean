/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Reduced sine blocks 150 through 152 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and 160 columns in block 150. -/
theorem upper_batch_150 : upperBatch 150 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 151. -/
theorem upper_batch_151 : upperBatch 151 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 152. -/
theorem upper_batch_152 : upperBatch 152 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
