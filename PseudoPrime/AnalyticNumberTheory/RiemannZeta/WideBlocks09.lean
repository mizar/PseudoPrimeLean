/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 27 through 29 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 27. -/
theorem wide_batch_27 : wideBatch 27 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 28. -/
theorem wide_batch_28 : wideBatch 28 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 29. -/
theorem wide_batch_29 : wideBatch 29 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
