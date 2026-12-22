/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 63 through 65 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 63. -/
theorem wide_batch_63 : wideBatch 63 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 64. -/
theorem wide_batch_64 : wideBatch 64 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 65. -/
theorem wide_batch_65 : wideBatch 65 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
