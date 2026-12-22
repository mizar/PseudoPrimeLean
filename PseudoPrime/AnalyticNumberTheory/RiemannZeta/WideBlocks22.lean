/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 66 through 68 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 66. -/
theorem wide_batch_66 : wideBatch 66 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 67. -/
theorem wide_batch_67 : wideBatch 67 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 68. -/
theorem wide_batch_68 : wideBatch 68 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
