/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 0 through 2 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 0. -/
theorem wide_batch_0 : wideBatch 0 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 1. -/
theorem wide_batch_1 : wideBatch 1 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 2. -/
theorem wide_batch_2 : wideBatch 2 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
