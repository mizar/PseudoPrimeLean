/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper

/-! # Reduced sine blocks 174 through 176 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and 160 columns in block 174. -/
theorem upper_batch_174 : upperBatch 174 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 175. -/
theorem upper_batch_175 : upperBatch 175 = true := by decide +kernel

/-- Verify the two overlaps and 160 columns in block 176. -/
theorem upper_batch_176 : upperBatch 176 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
