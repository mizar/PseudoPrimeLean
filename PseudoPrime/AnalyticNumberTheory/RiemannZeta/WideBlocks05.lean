/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 15 through 17 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 15. -/
theorem wide_batch_15 : wideBatch 15 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 16. -/
theorem wide_batch_16 : wideBatch 16 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 17. -/
theorem wide_batch_17 : wideBatch 17 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
