/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 123 through 125 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 123. -/
theorem wide_batch_123 : wideBatch 123 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 124. -/
theorem wide_batch_124 : wideBatch 124 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 125. -/
theorem wide_batch_125 : wideBatch 125 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
