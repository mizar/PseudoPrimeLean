/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 60 through 62 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 60. -/
theorem wide_batch_60 : wideBatch 60 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 61. -/
theorem wide_batch_61 : wideBatch 61 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 62. -/
theorem wide_batch_62 : wideBatch 62 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
