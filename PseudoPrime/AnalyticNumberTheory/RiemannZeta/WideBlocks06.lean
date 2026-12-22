/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 18 through 20 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 18. -/
theorem wide_batch_18 : wideBatch 18 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 19. -/
theorem wide_batch_19 : wideBatch 19 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 20. -/
theorem wide_batch_20 : wideBatch 20 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
