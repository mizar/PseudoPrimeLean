/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 39 through 41 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 39. -/
theorem wide_batch_39 : wideBatch 39 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 40. -/
theorem wide_batch_40 : wideBatch 40 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 41. -/
theorem wide_batch_41 : wideBatch 41 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
