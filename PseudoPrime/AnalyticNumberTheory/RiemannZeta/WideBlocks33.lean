/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 99 through 101 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 99. -/
theorem wide_batch_99 : wideBatch 99 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 100. -/
theorem wide_batch_100 : wideBatch 100 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 101. -/
theorem wide_batch_101 : wideBatch 101 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
