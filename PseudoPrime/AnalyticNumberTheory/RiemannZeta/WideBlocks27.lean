/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 81 through 83 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 81. -/
theorem wide_batch_81 : wideBatch 81 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 82. -/
theorem wide_batch_82 : wideBatch 82 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 83. -/
theorem wide_batch_83 : wideBatch 83 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
