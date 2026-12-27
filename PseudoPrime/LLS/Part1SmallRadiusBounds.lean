/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.Statement
public import PseudoPrime.Analysis.LogTaylorBounds

/-! # Uniform finite caps for the original LLS Part 1 radius -/

@[expose] public section

namespace PseudoPrime.LLS

/-- Claim: a rational Taylor interval gives log(705) >= 3279/500.
Proof: exact kernel arithmetic. Role: compare the larger finite cap with the squared logarithm. -/
theorem lls_log705_check : Analysis.rationalLogIntervalCheck 705 10 20 (3279 / 500) 7 = true := by
  decide +kernel

end PseudoPrime.LLS
