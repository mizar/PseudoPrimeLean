/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Reduced sine blocks 147 through 149 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and 160 columns in block 147. -/
theorem upper_batch_147 : upperBatch 147 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 148. -/
theorem upper_batch_148 : upperBatch 148 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 149. -/
theorem upper_batch_149 : upperBatch 149 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
