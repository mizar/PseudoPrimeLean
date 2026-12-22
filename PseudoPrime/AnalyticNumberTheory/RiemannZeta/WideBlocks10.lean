/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 30 through 32 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 30. -/
theorem wide_batch_30 : wideBatch 30 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 31. -/
theorem wide_batch_31 : wideBatch 31 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 32. -/
theorem wide_batch_32 : wideBatch 32 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
