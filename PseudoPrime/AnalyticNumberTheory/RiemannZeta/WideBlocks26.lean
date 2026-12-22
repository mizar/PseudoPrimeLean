/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 78 through 80 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 78. -/
theorem wide_batch_78 : wideBatch 78 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 79. -/
theorem wide_batch_79 : wideBatch 79 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 80. -/
theorem wide_batch_80 : wideBatch 80 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
