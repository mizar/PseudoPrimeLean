/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 117 through 119 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 117. -/
theorem wide_batch_117 : wideBatch 117 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 118. -/
theorem wide_batch_118 : wideBatch 118 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 119. -/
theorem wide_batch_119 : wideBatch 119 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
