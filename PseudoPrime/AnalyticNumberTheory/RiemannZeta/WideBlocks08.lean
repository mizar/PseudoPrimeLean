/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 24 through 26 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 24. -/
theorem wide_batch_24 : wideBatch 24 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 25. -/
theorem wide_batch_25 : wideBatch 25 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 26. -/
theorem wide_batch_26 : wideBatch 26 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
